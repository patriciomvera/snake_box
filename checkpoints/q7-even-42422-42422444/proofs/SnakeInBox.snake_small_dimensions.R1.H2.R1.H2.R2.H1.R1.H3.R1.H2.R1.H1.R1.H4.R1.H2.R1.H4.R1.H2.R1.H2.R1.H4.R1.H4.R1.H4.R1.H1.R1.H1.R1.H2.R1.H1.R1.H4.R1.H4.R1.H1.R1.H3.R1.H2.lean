import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s25284 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 8043735265026314502172) (lf 548883) (lf 548883)) (node (lf 12349489300) (lf 1117009263874179130) (lf 12349489300) (lf 12349489300)) (node (lf 15101305045) (lf 972859992011636758) (lf 15101305045) (lf 15101305045)) (lf 3522861)) (node (node (lf 14161240211) (lf 1080969471201902632) (lf 14161240211) (lf 14161240211)) (node (lf 15235342531) (lf 1053947873035337792) (lf 15235342531) (lf 15235342531)) (node (lf 1908841) (lf 96767761924122) (lf 1908841) (lf 1908841)) (lf 3391869)) (node (node (lf 120407194837147) (lf 864785693300752428) (lf 120407194837147) (lf 120407194837147)) (node (lf 181426532737090) (lf 1026943874704900182) (lf 181426532737090) (lf 181426532737090)) (lf 62129856929895) (lf 131950724382778)) (node (node (lf 819750800901554310) (lf 9150449851752004452406) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 103367511405016791359471638) (lf 138000118939690) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1693419988130267224) (lf 774704900767809564))) (node (node (node (lf 1597603) (lf 8634058096983858167836) (lf 1597603) (lf 1597603)) (node (lf 1515703) (lf 125351171489850) (lf 1515703) (lf 1515703)) (node (lf 1008928926708973726) (lf 765703205245239334) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3162443)) (node (node (lf 1745045) (lf 123159664312360) (lf 1745045) (lf 1745045)) (node (lf 125908377182403) (lf 8855401035659521736776) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139051561) (lf 1071953479478394918) (lf 57731139051561) (lf 57731139051561)) (lf 1026906486276390940)) (node (node (lf 121506840682637) (lf 9150539918246993887276) (lf 121506840682637) (lf 121506840682637)) (node (lf 120959836651660) (lf 1080987070501879898) (lf 120959836651660) (lf 120959836651660)) (lf 132507192074417) (lf 1080969473014235200)) (node (node (lf 129204227498147) (lf 8043744286519220420662) (lf 129204227498147) (lf 129204227498147)) (node (lf 66526426882121) (lf 1130525562596212762) (lf 66526426882121) (lf 66526426882121)) (lf 2105595) (lf 8412490002516081475612))) (node (node (node (lf 1237127) (lf 954857684640038952) (lf 1237127) (lf 1237127)) (node (lf 4362575931) (lf 8633977051981774651456) (lf 4362575931) (lf 4362575931)) (node (lf 6913040483) (lf 122058139828318) (lf 6913040483) (lf 6913040483)) (lf 3514795)) (node (node (lf 10805764245) (lf 131948912361512) (lf 10805764245) (lf 10805764245)) (node (lf 1468229559387742274) (lf 8043744303011894837332) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 61030211084363) (lf 127555698294888) (lf 61030211084363) (lf 61030211084363)) (lf 819749699509993516)) (node (node (lf 12953329821) (lf 1080987067414872108) (lf 12953329821) (lf 12953329821)) (node (lf 14698586323) (lf 136354475212902) (lf 14698586323) (lf 14698586323)) (lf 2023651) (lf 1026937272601968724)) (node (node (lf 1062946280693907620) (lf 8634103147273783115830) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101272277) (lf 138001058709546) (lf 15101272277) (lf 15101272277)) (lf 17248821441) (lf 9150404801462079504412))) (node (node (node (lf 1695883) (lf 105557411708968) (lf 1695883) (lf 1695883)) (node (lf 141300197630113) (lf 9150548936441364922432) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108474425509) (lf 101165137231894) (lf 128108474425509) (lf 128108474425509)) (lf 3457393)) (node (node (lf 12416458889) (lf 900814488306401324) (lf 12416458889) (lf 12416458889)) (node (lf 7047028805) (lf 1080987070099226708) (lf 7047028805) (lf 7047028805)) (node (lf 7315742821) (lf 1044953873154637912) (lf 7315742821) (lf 7315742821)) (lf 1026920779927552054)) (node (node (lf 15235113123) (lf 981884780365168694) (lf 15235113123) (lf 15235113123)) (node (lf 102762974726246480931749908) (lf 137998776729622) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8121147479) (lf 125359359090788)) (node (node (lf 131953275027628) (lf 1080969471201902650) (lf 131953275027628) (lf 131953275027628)) (node (lf 12765570287955624935450) (lf 1130534361910591562) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3326231) (lf 1008911880116764700)))) (node (node (node (node (lf 1138821) (lf 8634031075386093895708) (lf 1138821) (lf 1138821)) (node (lf 1499191) (lf 1117010363385823290) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 90170692010020) (lf 14832803997) (lf 14832803997)) (lf 3350935)) (node (node (lf 46731190509573) (lf 1026930672914726952) (lf 46731190509573) (lf 46731190509573)) (node (lf 1613893) (lf 9150639008433912496192) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 7453250302382673575962) (lf 57731273498665) (lf 57731273498665)) (lf 3506557)) (node (node (lf 8043492070650799079562) (lf 8412616112101741101100) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14698504387) (lf 1117015867252473942) (lf 14698504387) (lf 14698504387)) (lf 132507192090831) (lf 954868683179196480)) (node (node (lf 819750800901554310) (lf 1008916279908171830) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 122609976631495) (lf 1130496975025029142) (lf 122609976631495) (lf 122609976631495)) (lf 1153058410315186360) (lf 900805692213231644))) (node (node (node (lf 4630683653) (lf 123155772129308) (lf 4630683653) (lf 4630683653)) (node (lf 16711622839) (lf 128649974825018) (lf 16711622839) (lf 16711622839)) (node (lf 123710025212121) (lf 972868788104658982) (lf 123710025212121) (lf 123710025212121)) (lf 3375445)) (node (node (lf 1237015) (lf 119853613269032) (lf 1237015) (lf 1237015)) (node (lf 125908377215173) (lf 1026943873765376072) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500509225) (lf 972878685722574886) (lf 66527500509225) (lf 66527500509225)) (lf 9328607272)) (node (node (lf 990878240020267148) (lf 8634040091381441675308) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129757137633420) (lf 8855464095949909688410) (lf 129757137633420) (lf 129757137633420)) (lf 1153054011731837160) (lf 963880280480464968)) (node (node (lf 1053936882281627786) (lf 9150548930943806783542) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123709622509781) (lf 16845766816) (lf 123709622509781) (lf 123709622509781)) (lf 2105565) (lf 9150359765465805717532))) (node (node (node (lf 109960357789828) (lf 1116987273641295912) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362575901) (lf 1008922877649125440) (lf 4362575901) (lf 4362575901)) (node (lf 6913024035) (lf 972885280779075652) (lf 6913024035) (lf 6913024035)) (lf 3457381)) (node (node (lf 10805764233) (lf 7084369473998944649260) (lf 10805764233) (lf 10805764233)) (node (lf 118211393151171) (lf 8634040113371674230868) (lf 118211393151171) (lf 118211393151171)) (node (lf 61030076604459) (lf 999907980739330118) (lf 61030076604459) (lf 61030076604459)) (lf 94567328956460)) (node (node (lf 1008911880453079196) (lf 8855464070661142249516) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14430134467) (lf 1080989262411513956) (lf 14430134467) (lf 14430134467)) (lf 2056403) (lf 981902375571374166)) (node (node (lf 11879702699) (lf 1116992771199909942) (lf 11879702699) (lf 11879702699)) (node (lf 136904298930377) (lf 1130534359763107882) (lf 136904298930377) (lf 136904298930377)) (lf 3227907) (lf 963856087936090140))) (node (node (node (lf 1433759) (lf 125351036928040) (lf 1433759) (lf 1433759)) (node (lf 140750441808032) (lf 8634058116775067467840) (lf 140750441808032) (lf 140750441808032)) (node (lf 1062977070778040516) (lf 12349472908) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3473779)) (node (node (lf 828750302433935496) (lf 123156845510700) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 128106595147913) (lf 8855464092651374805076) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693613) (lf 7969885260326791331908) (lf 7315693613) (lf 7315693613)) (lf 1080963975456096310)) (node (node (lf 11611185315) (lf 1053942375476838454) (lf 11611185315) (lf 11611185315)) (node (lf 990910679573217428) (lf 137999850471462) (lf 990910679573217428) (lf 990910679573217428)) (lf 974903) (lf 136354475335800)) (node (node (lf 1466419) (lf 981894675969933370) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 1130534363923857512) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522845) (lf 8855301932278463594524)))) (node (node (node (node (lf 1204359) (lf 1008923974744850460) (lf 1204359) (lf 1204359)) (node (lf 135801968320663) (lf 1053962166686400570) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025195735) (lf 107762878054468) (lf 123710025195735) (lf 123710025195735)) (lf 3178821)) (node (node (lf 14295408787) (lf 1117002666804314152) (lf 14295408787) (lf 14295408787)) (node (lf 11953868501719538221060) (lf 8412670170690432434248) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66527500755017) (lf 108863463620678) (lf 66527500755017) (lf 66527500755017)) (lf 3408255)) (node (node (lf 1286173) (lf 9150485875051465343020) (lf 1286173) (lf 1286173)) (node (lf 129207314768067) (lf 1053959967663243350) (lf 129207314768067) (lf 129207314768067)) (lf 1080995317913600174) (lf 981890280943468608)) (node (node (lf 162734700568612) (lf 9150485880549023481910) (lf 162734700568612) (lf 162734700568612)) (node (lf 8191327264458147414166) (lf 1130525562327777302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056427) (lf 1116978477548240924))) (node (node (node (lf 13221568645) (lf 8634103132980131954716) (lf 13221568645) (lf 13221568645)) (node (lf 16711688377) (lf 1117021358502264890) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490593) (lf 12349472904) (lf 141302345490593) (lf 141302345490593)) (lf 3359063)) (node (node (lf 1252047979033059346) (lf 125359358771240) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 14295801989) (lf 1026930673049174088) (lf 14295801989) (lf 14295801989)) (node (lf 136905372803273) (lf 7453376409769309945894) (lf 136905372803273) (lf 136905372803273)) (lf 119856096297000)) (node (node (lf 14966595743) (lf 8412697176895033917484) (lf 14966595743) (lf 14966595743)) (node (lf 14966972615) (lf 9150639022727563657306) (lf 14966972615) (lf 14966972615)) (lf 1153054011731804336) (lf 109960491745352)) (node (node (lf 11068532865973856059428) (lf 8855419040162426601526) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 123709622509769) (lf 138004682506350) (lf 123709622509769) (lf 123709622509769)) (lf 974943) (lf 7822239228152575868956))) (node (node (node (lf 1663115) (lf 954863182198259752) (lf 1663115) (lf 1663115)) (node (lf 532535) (lf 8855392024062220468288) (lf 532535) (lf 532535)) (node (lf 15772442819) (lf 999907978054975558) (lf 15772442819) (lf 15772442819)) (lf 3424615)) (node (node (lf 14563860617) (lf 8043600165833586163756) (lf 14563860617) (lf 14563860617)) (node (lf 963883583378350214) (lf 8412697198885266473044) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 13355929156955920744490) (lf 1071984266475061352) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 864791193341919286)) (node (node (lf 11208532131) (lf 1116987273641771052) (lf 11208532131) (lf 11208532131)) (node (lf 1744981) (lf 9150666049822886068324) (lf 1744981) (lf 1744981)) (lf 1728691) (lf 1053959969877868630)) (node (node (lf 16040452267) (lf 900825483422728250) (lf 16040452267) (lf 16040452267)) (node (lf 9150593986187843240136) (lf 127555697811560) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3514795) (lf 85768752545820))) (node (node (node (lf 1204243) (lf 136347495383080) (lf 1204243) (lf 1204243)) (node (lf 5033730115) (lf 123158188048448) (lf 5033730115) (lf 5033730115)) (node (lf 1062977070777794724) (lf 828753600833699860) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3424633)) (node (node (lf 972878685320429704) (lf 1080958476085575724) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1044953874296258756) (lf 1117009263874326612) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726061) (lf 8560262136579375169606) (lf 15906726061) (lf 15906726061)) (lf 109960491499578)) (node (node (lf 15369347237) (lf 7822284278442500816950) (lf 15369347237) (lf 15369347237)) (node (lf 1761367) (lf 138001997955142) (lf 1761367) (lf 1761367)) (lf 16712130775) (lf 1080989264223535204)) (node (node (lf 1466531) (lf 1053952271081603130) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 87970863448084) (lf 1810525) (lf 1810525)) (lf 3457321) (lf 8043681221830785957916)))) (node (node (node (node (lf 1335435) (lf 9150548916650155622428) (lf 1335435) (lf 1335435)) (node (lf 9076626847213796245654) (lf 15033221178) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245099727) (lf 122056529215582) (lf 122610245099727) (lf 122610245099727)) (lf 3227975)) (node (node (lf 1286293) (lf 1053958868151468072) (lf 1286293) (lf 1286293)) (node (lf 117111478853827) (lf 9150539933640156676168) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129454227529) (lf 828753601907441700) (lf 62129454227529) (lf 62129454227529)) (lf 819740903416971292)) (node (node (lf 88521223397525) (lf 8412670155297269645356) (lf 88521223397525) (lf 88521223397525)) (node (lf 15906463885) (lf 9150666042126304673878) (lf 15906463885) (lf 15906463885)) (lf 7584211053) (lf 1026926277485690944)) (node (node (lf 1342130966025822242) (lf 8412670160794827784246) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 9076798001593970114710) (lf 1130496975293464602) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 893021) (lf 7379472334386467536924))) (node (node (node (lf 11074183301) (lf 819749693805658152) (lf 11074183301) (lf 11074183301)) (node (lf 3959840811) (lf 8043681241621995257920) (lf 3959840811) (lf 3959840811)) (node (lf 1153045214564941984) (lf 107764488667204) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359067)) (node (node (lf 14429708439) (lf 136354475212840) (lf 14429708439) (lf 14429708439)) (node (lf 1630279) (lf 1080973869248725064) (lf 1630279) (lf 1630279)) (node (lf 136355080077512) (lf 1044936280029069354) (lf 136355080077512) (lf 136355080077512)) (lf 9328967720)) (node (node (lf 999887088878043286) (lf 9150566939844758159404) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 5839167571) (lf 1080989269927788644) (lf 5839167571) (lf 5839167571)) (lf 811091) (lf 1117002667811340360)) (node (node (lf 97318390292645) (lf 1053965470321688630) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564384969) (lf 1130525563401519142) (lf 14564384969) (lf 14564384969)) (lf 17249018081) (lf 8412535038512355262492))) (node (node (node (lf 11611119757) (lf 100062403674152) (lf 11611119757) (lf 11611119757)) (node (lf 21475369020) (lf 8412679173491640680512) (lf 21475369020) (lf 21475369020)) (node (lf 107598678076773038304280644) (lf 999917873659625560) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457387)) (node (node (lf 14563942549) (lf 8633895976193365557292) (lf 14563942549) (lf 14563942549)) (node (lf 48933166964805) (lf 9150566961834990714964) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224435015574619766954) (lf 1044943977549987910) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 963870385144250422)) (node (node (lf 11476983971) (lf 864791188308705334) (lf 11476983971) (lf 11476983971)) (node (lf 51132995510293) (lf 9150666053121420951658) (lf 51132995510293) (lf 51132995510293)) (lf 958549) (lf 1026940571136852058)) (node (node (lf 132503030849709) (lf 123158187737146) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909840411) (lf 1130514570432561222) (lf 52232909840411) (lf 52232909840411)) (lf 3211543) (lf 7379562406379015110684))) (node (node (node (lf 10134659219) (lf 123158187737128) (lf 10134659219) (lf 10134659219)) (node (lf 14161584323) (lf 1026926275002662976) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 972878684648833046) (lf 61029808136231) (lf 61029808136231)) (lf 3539321)) (node (node (lf 1270046982634954770) (lf 7896071249239915102252) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1044953874296258696) (lf 1008926177660452950) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1941733) (lf 125353654517818)) (node (node (lf 1368103) (lf 8412580088802280210486) (lf 1368103) (lf 1368103)) (node (lf 47834326425623) (lf 138004279656552) (lf 47834326425623) (lf 47834326425623)) (lf 2039929) (lf 136348770959462)) (node (node (lf 12416606373) (lf 981901273039798330) (lf 12416606373) (lf 12416606373)) (node (lf 15101305051) (lf 87970997665814) (lf 15101305051) (lf 15101305051)) (lf 3309867) (lf 8633977032190565351452))))) (node (node (node (node (node (lf 548899) (lf 1008922875233206300) (lf 548899) (lf 548899)) (node (lf 101167016476820) (lf 123159664312378) (lf 101167016476820) (lf 101167016476820)) (node (lf 1843421) (lf 747682209665957914) (lf 1843421) (lf 1843421)) (lf 3391803)) (node (node (lf 7748434236364146507923) (lf 1116998268757737512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161633475) (lf 1080969471202213952) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 101165808435226) (lf 62129454243941) (lf 62129454243941)) (lf 3416479)) (node (node (lf 120407060603027) (lf 8633941012189639344172) (lf 120407060603027) (lf 120407060603027)) (node (lf 13893198019) (lf 123159664443478) (lf 13893198019) (lf 13893198019)) (lf 7584211051) (lf 136348770959418)) (node (node (lf 95668720124038) (lf 7822320307239519846454) (lf 95668720124038) (lf 95668720124038)) (node (lf 122610110881991) (lf 138004682342510) (lf 122610110881991) (lf 122610110881991)) (lf 136905775456473) (lf 819740897712603164))) (node (node (node (lf 7158066364012550996100) (lf 8855419025868775440412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16711622839) (lf 1053967664244621370) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926708908190) (lf 101166210940966) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195211)) (node (node (lf 10537312389) (lf 117654589980712) (lf 10537312389) (lf 10537312389)) (node (lf 14295834821) (lf 1008926176720928840) (lf 14295834821) (lf 14295834821)) (node (lf 66528037642313) (lf 882806693175001126) (lf 66528037642313) (lf 66528037642313)) (lf 85771235934236)) (node (node (lf 720662262378037388) (lf 1008923975818592300) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129755929673868) (lf 1117015867520909402) (lf 129755929673868) (lf 129755929673868)) (lf 141303419363505) (lf 1116998269764829248)) (node (node (lf 783720904639398026) (lf 1008923976489680950) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 66526426865737) (lf 1130534358689366042) (lf 66526426865737) (lf 66526426865737)) (lf 2056429) (lf 774704904660156444))) (node (node (node (lf 1368199) (lf 981879282806915112) (lf 1368199) (lf 1368199)) (node (lf 4094124077) (lf 9150485886046581620800) (lf 4094124077) (lf 4094124077)) (node (lf 7181475939) (lf 127555697967208) (lf 7181475939) (lf 7181475939)) (lf 3375461)) (node (node (lf 10134659209) (lf 136347495743528) (lf 10134659209) (lf 10134659209)) (node (lf 113812943986883) (lf 1008923978502946900) (lf 113812943986883) (lf 113812943986883)) (node (lf 61030211084331) (lf 130854233178222) (lf 61030211084331) (lf 61030211084331)) (lf 864785695783780396)) (node (node (lf 15100813469) (lf 1117015864433901612) (lf 15100813469) (lf 15100813469)) (node (lf 14295916739) (lf 1080992568462671978) (lf 14295916739) (lf 14295916739)) (lf 2023635) (lf 1053958870366240852)) (node (node (lf 1062946280693907596) (lf 8855464076158700388406) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136903762026697) (lf 1130512369530224682) (lf 136903762026697) (lf 136903762026697)) (lf 1157561459784024256) (lf 864776894657544220))) (node (node (node (lf 1302663) (lf 109955995090984) (lf 1302663) (lf 1302663)) (node (lf 106115221553312) (lf 1008926176184057920) (lf 106115221553312) (lf 106115221553312)) (node (lf 125909316706469) (lf 765696608443908122) (lf 125909316706469) (lf 125909316706469)) (lf 3482023)) (node (node (lf 14563942537) (lf 954857684640153644) (lf 14563942537) (lf 14563942537)) (node (lf 7047159881) (lf 1117015867118256212) (lf 7047159881) (lf 7047159881)) (node (lf 7315742765) (lf 1071975470918910040) (lf 7315742765) (lf 7315742765)) (lf 100064618659894)) (node (node (lf 8338730055520019054755) (lf 123157516599350) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 102762974726248130400518164) (lf 137999045165082) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8121147447) (lf 15033491558)) (node (node (lf 1080969475564880044) (lf 1116998268757737530) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12765561280206010400794) (lf 1130525566756962392) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3195163) (lf 8412580074508629049372)))) (node (node (node (node (lf 1204357) (lf 8855392004271011168284) (lf 1204357) (lf 1204357)) (node (lf 3691405335) (lf 123159932780602) (lf 3691405335) (lf 3691405335)) (node (lf 1810589) (lf 91270203637798) (lf 1810589) (lf 1810589)) (lf 3440961)) (node (node (lf 10182981046450943836164) (lf 109958008471592) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55531042021443) (lf 9150666030031676768320) (lf 55531042021443) (lf 55531042021443)) (node (lf 66528037642343) (lf 1044936278955327514) (lf 66528037642343) (lf 66528037642343)) (lf 3539325)) (node (node (lf 981871590655615114) (lf 900814490319781932) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15772246211) (lf 1026938369630568534) (lf 15772246211) (lf 15772246211)) (lf 132507192090799) (lf 954868683447631936)) (node (node (lf 57727112241189) (lf 8412616117599299239990) (lf 57727112241189) (lf 57727112241189)) (node (lf 135804653068487) (lf 138001058545686) (lf 135804653068487) (lf 135804653068487)) (lf 1153058410315055288) (lf 954848888546983964))) (node (node (node (lf 9463472261) (lf 1053965468576858140) (lf 9463472261) (lf 9463472261)) (node (lf 1581241) (lf 131948912361530) (lf 1581241) (lf 1581241)) (node (lf 123710025212065) (lf 1071947979906990118) (lf 123710025212065) (lf 123710025212065)) (lf 3391829)) (node (node (lf 152835740327954) (lf 1053962166686400552) (lf 152835740327954) (lf 152835740327954)) (node (lf 117111478853765) (lf 123158724919368) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803301) (lf 999900283486847014) (lf 136905372803301) (lf 136905372803301)) (lf 105562176487464)) (node (node (lf 990879889489035404) (lf 8855401020266358947884) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13893198023) (lf 1053962166686498906) (lf 13893198023) (lf 13893198023)) (lf 9445818464107210014896) (lf 981894678989979720)) (node (node (lf 1053937981793255562) (lf 1008926175512969270) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119311441764553) (lf 138001998151750) (lf 119311441764553) (lf 119311441764553)) (lf 1941725) (lf 819740897981153308))) (node (node (node (lf 1155211) (lf 100059450884136) (lf 1155211) (lf 1155211)) (node (lf 4094009373) (lf 8412670166292385923136) (lf 4094009373) (lf 4094009373)) (node (lf 15772459235) (lf 1044942874817134660) (lf 15772459235) (lf 15772459235)) (lf 3506533)) (node (node (lf 12416458903) (lf 7379517379178834346028) (lf 12416458903) (lf 12416458903)) (node (lf 7896134315035445444742) (lf 8855401042256591503444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 58830516477995) (lf 1071965574777389126) (lf 58830516477995) (lf 58830516477995)) (lf 1116987274916986924)) (node (node (lf 2617548835) (lf 9150611975841031946284) (lf 2617548835) (lf 2617548835)) (node (lf 14430134419) (lf 1117018059967348836) (lf 14430134419) (lf 14430134419)) (lf 2056371) (lf 123159664713814)) (node (node (lf 11879702695) (lf 8855491097756464660534) (lf 11879702695) (lf 11879702695)) (node (lf 15101272265) (lf 12349472885) (lf 15101272265) (lf 15101272265)) (lf 3260675) (lf 981870486714007580))) (node (node (node (lf 1695903) (lf 6845579304) (lf 1695903) (lf 1695903)) (node (lf 1153027619828400288) (lf 8855419045659984740416) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1062977070778040484) (lf 127555161129064) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3252619)) (node (node (lf 972865490509791368) (lf 1026915279751823404) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 119310502109321) (lf 9150611997831264501844) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177963) (lf 8560181070686570725444) (lf 16175177963) (lf 16175177963)) (lf 1116992772475125814)) (node (node (lf 125905692565667) (lf 1080963973643714614) (lf 125905692565667) (lf 125905692565667)) (node (lf 972894631594852500) (lf 138000118906922) (lf 972894631594852500) (lf 972894631594852500)) (lf 7986798679) (lf 136354475368568)) (node (node (lf 3959873587) (lf 123158724673594) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675162) (lf 10738565256) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211559) (lf 9150449837458353291292)))) (node (node (node (node (lf 1335431) (lf 8412679153700431380508) (lf 1335431) (lf 1335431)) (node (lf 828762948696850582) (lf 1080983764853276730) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123710025195727) (lf 108862389682246) (lf 123710025195727) (lf 123710025195727)) (lf 3260741)) (node (node (lf 10537312403) (lf 981901273039798312) (lf 10537312403) (lf 10537312403)) (node (lf 11953940559313576148996) (lf 954873079011115080) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500754985) (lf 118759068270680) (lf 66527500754985) (lf 66527500754985)) (lf 3441023)) (node (node (lf 33537051025429) (lf 7896161321232462676012) (lf 33537051025429) (lf 33537051025429)) (node (lf 8634058124478159274122) (lf 1080981565830119510) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 131957436039342) (lf 981890281211904064)) (node (node (lf 1400875) (lf 7896161326730020814902) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061571222) (lf 1130534358420930582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056411) (lf 6715389547731715719196))) (node (node (node (lf 10000375941) (lf 8855464061865049227292) (lf 10000375941) (lf 10000375941)) (node (lf 4094124083) (lf 1117024657037197370) (lf 4094124083) (lf 4094124083)) (node (lf 123709890961569) (lf 108863463424070) (lf 123709890961569) (lf 123709890961569)) (lf 3490135)) (node (node (lf 12282159251) (lf 15033221160) (lf 12282159251) (lf 12282159251)) (node (lf 15369543813) (lf 8855464086054305038408) (lf 15369543813) (lf 15369543813)) (node (lf 1117024664621449416) (lf 8560181054193896308774) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 15033491496)) (node (node (lf 10671579287) (lf 981879283612598316) (lf 10671579287) (lf 10671579287)) (node (lf 16040714439) (lf 9150666044325327929434) (lf 16040714439) (lf 16040714439)) (lf 1153054011597586608) (lf 1053952273028038728)) (node (node (lf 1351139265865949226) (lf 9150566945342316298294) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 136904298930391) (lf 1130496976098770982) (lf 136904298930391) (lf 136904298930391)) (lf 909407) (lf 7896026204447548293148))) (node (node (node (lf 95118293049477) (lf 981884780365135912) (lf 95118293049477) (lf 95118293049477)) (node (lf 483383) (lf 9150539929242110165056) (lf 483383) (lf 483383)) (node (lf 15772442787) (lf 1044943974328762438) (lf 15772442787) (lf 15772442787)) (lf 3457383)) (node (node (lf 14564139159) (lf 1008906383632285740) (lf 14564139159) (lf 14564139159)) (node (lf 963883583311200390) (lf 981901273845153876) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9224444023324234498250) (lf 891820490707484740) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 900819990092513334)) (node (node (lf 11476967587) (lf 8855491092258906521644) (lf 11476967587) (lf 11476967587)) (node (lf 51132995625029) (lf 1080992560946430054) (lf 51132995625029) (lf 51132995625029)) (lf 1126035161941164210) (lf 1080981567642140758)) (node (node (lf 16040452263) (lf 954868679756480570) (lf 16040452263) (lf 16040452263)) (node (lf 52233044189259) (lf 138004280049768) (lf 52233044189259) (lf 52233044189259)) (lf 3195157) (lf 1053928081825677340))) (node (node (node (lf 1543675923) (lf 954868679756480552) (lf 1543675923) (lf 1543675923)) (node (lf 5033746499) (lf 1053965470992777280) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 1071953478270435348) (lf 61029942616135) (lf 61029942616135)) (lf 3449251)) (node (node (lf 972878685320413320) (lf 1116987273641410604) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 972888033719779464) (lf 8855491114249139077204) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177957) (lf 8781623065464292442182) (lf 16175177957) (lf 16175177957)) (lf 119856096297018)) (node (node (lf 125905692565637) (lf 7896071254737473241142) (lf 125905692565637) (lf 125905692565637)) (node (lf 52232775721031) (lf 138002266390602) (lf 52232775721031) (lf 52232775721031)) (lf 16712130743) (lf 1117018061242564708)) (node (node (lf 1466515) (lf 1080973869248479290) (lf 1466515) (lf 1466515)) (node (lf 6241869909) (lf 101165002981396) (lf 6241869909) (lf 6241869909)) (lf 3195179) (lf 1008916278163341340)))) (node (node (node (node (lf 1597579) (lf 1008926173768138780) (lf 1597579) (lf 1597579)) (node (lf 1107986675685179542) (lf 128657893703738) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610245099679) (lf 127554087354472) (lf 122610245099679) (lf 122610245099679)) (lf 3260743)) (node (node (lf 14295474325) (lf 1080980466318344232) (lf 14295474325) (lf 14295474325)) (node (lf 125907571876035) (lf 1008923977697640520) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454227497) (lf 7305676356389798494246) (lf 62129454227497) (lf 62129454227497)) (lf 900805696441352220)) (node (node (lf 88521223397517) (lf 954857685848326188) (lf 88521223397517) (lf 88521223397517)) (node (lf 14832672909) (lf 1026943874973335642) (lf 14832672909) (lf 14832672909)) (lf 7584211049) (lf 105562176798784)) (node (node (lf 1342130966965354539) (lf 954863183406465078) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1777753) (lf 138001058578458) (lf 1777753) (lf 1777753)) (lf 892989) (lf 7822194192156302082076))) (node (node (node (lf 13221666949) (lf 94561892663336) (lf 13221666949) (lf 13221666949)) (node (lf 3959840795) (lf 1008916280579260480) (lf 3959840795) (lf 3959840795)) (node (lf 1153045214564909216) (lf 108864000294982) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3391835)) (node (node (lf 14429905047) (lf 125351171489832) (lf 14429905047) (lf 14429905047)) (node (lf 56630687899719) (lf 1117002666804559944) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355549880520) (lf 1071957877793341482) (lf 136355549880520) (lf 136355549880520)) (lf 128652189450280)) (node (node (lf 10805829789) (lf 1026943871886327852) (lf 10805829789) (lf 10805829789)) (node (lf 6107603027) (lf 1117018066946818148) (lf 6107603027) (lf 6107603027)) (lf 679987) (lf 963886877550231636)) (node (node (lf 97318390292621) (lf 1080987068085960758) (lf 97318390292621) (lf 97318390292621)) (node (lf 16711885015) (lf 1044926380867649574) (lf 16711885015) (lf 16711885015)) (lf 17249018049) (lf 819740900933943324))) (node (node (node (lf 774704907278172292) (lf 1053942375476805672) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106115288670369) (lf 963875880219361344) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678076773038304280612) (lf 1044953869933412440) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3285391)) (node (node (lf 12416360585) (lf 8855256905078282829868) (lf 12416360585) (lf 12416360585)) (node (lf 5973286983) (lf 1026943874570682452) (lf 5973286983) (lf 5973286983)) (node (lf 9224444022773874507946) (lf 1071965575314260038) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 981884783653765174)) (node (node (lf 12013854883) (lf 900819985864540214) (lf 12013854883) (lf 12013854883)) (node (lf 102762974726248130400632900) (lf 137999045009434) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023543) (lf 1053962168901124186)) (node (node (lf 132504104607919) (lf 1026926274868150330) (lf 132504104607919) (lf 132504104607919)) (node (lf 50033349713947) (lf 1130525565549002822) (lf 50033349713947) (lf 50033349713947)) (lf 3227927) (lf 7822284264148849655836))) (node (node (node (lf 10403094675) (lf 1026926274868150312) (lf 10403094675) (lf 10403094675)) (node (lf 15235326147) (lf 8634103152771341254720) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 8781541974282720559126) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3187075)) (node (node (lf 1270064574820999186) (lf 8043645201829859950636) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 1044953874296242312) (lf 8412697199984778100822) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 15906676909) (lf 9060532282)) (node (node (lf 56628540153895) (lf 864791190858891318) (lf 56628540153895) (lf 56628540153895)) (node (lf 52232641372183) (lf 138004682309742) (lf 52232641372183) (lf 52232641372183)) (lf 13872496543863466164312) (lf 1080992562758418538)) (node (node (lf 12013838485) (lf 123159530078266) (lf 12013838485) (lf 12013838485)) (node (lf 14832853205) (lf 101165137199126) (lf 14832853205) (lf 14832853205)) (lf 3391789) (lf 8855337961075482624028))))) (node (node (node (node (node (lf 1161964990027153412) (lf 8412670146501176623132) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11946721428) (lf 1026938369496236090) (lf 11946721428) (lf 11946721428)) (node (lf 15101304989) (lf 101165405634586) (lf 15101304989) (lf 15101304989)) (lf 3522875)) (node (node (lf 1220629) (lf 954873077803057192) (lf 1220629) (lf 1220629)) (node (lf 15235375299) (lf 1116998268758048832) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 828753601236353050) (lf 66527500755045) (lf 66527500755045)) (lf 3441021)) (node (node (lf 120407194820755) (lf 8855301941074556616748) (lf 120407194820755) (lf 120407194820755)) (node (lf 14698537163) (lf 1053965472469172310) (lf 14698537163) (lf 14698537163)) (lf 7584211047) (lf 900825487650652224)) (node (node (lf 100066766635142) (lf 7896107283534492270646) (lf 100066766635142) (lf 100066766635142)) (node (lf 122610110881943) (lf 1130488178931875862) (lf 122610110881943) (lf 122610110881943)) (lf 136904835801273) (lf 85765799608348))) (node (node (node (lf 1089541) (lf 9150566931048665137180) (lf 1089541) (lf 1089541)) (node (lf 12953526455) (lf 1080989262411497530) (lf 12953526455) (lf 12953526455)) (node (lf 1008928926440472734) (lf 891803994811842598) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293515)) (node (node (lf 14295474325) (lf 123159932780584) (lf 14295474325) (lf 14295474325)) (node (lf 15369576645) (lf 8412697192288196706376) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642281) (lf 891813892429758502) (lf 66528037642281) (lf 66528037642281)) (lf 1053928084040663068)) (node (node (lf 990879889489084564) (lf 8412679162496524402732) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129757137682572) (lf 1026940568653824090) (lf 129757137682572) (lf 129757137682572)) (lf 132507057856689) (lf 1116998270033264704)) (node (node (lf 8633859947400709554314) (lf 963870382661222454) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1549287205854937160) (lf 137999850668070) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 2056413) (lf 8633850931400998748188))) (node (node (node (lf 1630343) (lf 123156845396008) (lf 1630343) (lf 1630343)) (node (lf 4094124061) (lf 7896161332227578953792) (lf 4094124061) (lf 4094124061)) (node (lf 7181492323) (lf 130854232850542) (lf 7181492323) (lf 7181492323)) (lf 3391845)) (node (node (lf 12416376981) (lf 1117024657037197352) (lf 12416376981) (lf 12416376981)) (node (lf 118210990497987) (lf 8412679184486756958292) (lf 118210990497987) (lf 118210990497987)) (node (lf 59930564976683) (lf 999906881227702340) (lf 59930564976683) (lf 59930564976683)) (lf 900814492534374444)) (node (node (lf 123708011454621) (lf 1026915279886385196) (lf 123708011454621) (lf 123708011454621)) (node (lf 14295916691) (lf 1117021365481701482) (lf 14295916691) (lf 14295916691)) (lf 2023603) (lf 1080980468130512980)) (node (node (lf 1062944631225090188) (lf 1053942375477198902) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564368585) (lf 1130514568553513002) (lf 14564368585) (lf 14564368585)) (lf 3162371) (lf 900805692213379100))) (node (node (node (lf 1433735) (lf 119852807700520) (lf 1433735) (lf 1433735)) (node (lf 140750441873584) (lf 8412697187890150195264) (lf 140750441873584) (lf 140750441873584)) (node (lf 130307766132901) (lf 1071941383105658906) (lf 130307766132901) (lf 130307766132901)) (lf 3359091)) (node (node (lf 14564139169) (lf 963864884029112364) (lf 14564139169) (lf 14564139169)) (node (lf 12101532535098123534404) (lf 1026937270118940756) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7584194661) (lf 1044957171689521246) (lf 7584194661) (lf 7584194661)) (lf 100064887095350)) (node (node (lf 1351717) (lf 1026920777309962294) (lf 1351717) (lf 1351717)) (node (lf 121510330671253) (lf 16845635720) (lf 121510330671253) (lf 121510330671253)) (lf 974951) (lf 15033524326)) (node (node (lf 131954281685166) (lf 954873077803057210) (lf 131954281685166) (lf 131954281685166)) (node (lf 122610245066955) (lf 1044957167193227358) (lf 122610245066955) (lf 122610245066955)) (lf 3244315) (lf 864776897207730204)))) (node (node (node (node (lf 1335429) (lf 9150539909450900865052) (lf 1335429) (lf 1335429)) (node (lf 30239992635415) (lf 1026940568519524410) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 11812470920) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 10537312403) (lf 1053952271081603112) (lf 10537312403) (lf 10537312403)) (node (lf 55531042054213) (lf 8043735289215570313288) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243913) (lf 101166211137574) (lf 62129454243913) (lf 62129454243913)) (lf 3359103)) (node (node (lf 981870491076804746) (lf 8633977040986658373676) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15772377291) (lf 8634103164865969160278) (lf 15772377291) (lf 15772377291)) (lf 131957436268750) (lf 963875882433953856)) (node (node (lf 1333122667058085924) (lf 8633977046484216512566) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 122609976533143) (lf 1130512368188047382) (lf 122609976533143) (lf 122609976533143)) (lf 1121531562716496056) (lf 981870486713860124))) (node (node (node (lf 10000343173) (lf 1080987066341130268) (lf 10000343173) (lf 10000343173)) (node (lf 16711688377) (lf 136347495743546) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490649) (lf 891806193835098154) (lf 141302345490649) (lf 141302345490649)) (lf 3424597)) (node (node (lf 152837887811602) (lf 1080983764853276712) (lf 152837887811602) (lf 152837887811602)) (node (lf 125907571875973) (lf 1053965471529648200) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789388489) (lf 1044936279760633894) (lf 132506789388489) (lf 132506789388489)) (lf 105562444922920)) (node (node (lf 10805829787) (lf 9150548925446248644652) (lf 10805829787) (lf 10805829787)) (node (lf 14966972619) (lf 1080983764853375066) (lf 14966972619) (lf 14966972619)) (lf 1085498367919587504) (lf 981894679258415176)) (node (node (lf 1417261) (lf 8412697182392592056374) (lf 1417261) (lf 1417261)) (node (lf 136903762043093) (lf 138002266587210) (lf 136903762043093) (lf 136903762043093)) (lf 140754267504860) (lf 7084369465202851627036))) (node (node (node (lf 1269899) (lf 864791188308672552) (lf 1269899) (lf 1269899)) (node (lf 4362559543) (lf 954868680964603968) (lf 4362559543) (lf 4362559543)) (node (lf 15369789635) (lf 909835985507401798) (lf 15369789635) (lf 15369789635)) (lf 3539301)) (node (node (lf 14563942551) (lf 7822239236948668891180) (lf 14563942551) (lf 14563942551)) (node (lf 927851487757353094) (lf 9150548947436481200212) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13355938164705535475786) (lf 999917876343980120) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 100064618299446)) (node (node (lf 2885984291) (lf 1053936877919060012) (lf 2885984291) (lf 2885984291)) (node (lf 14698569923) (lf 8855491123045232099428) (lf 14698569923) (lf 14698569923)) (lf 1859795) (lf 123159664746582)) (node (node (lf 16040468655) (lf 9150639002936354357302) (lf 16040468655) (lf 16040468655)) (node (lf 16711950553) (lf 16845832368) (lf 16711950553) (lf 16711950553)) (lf 3326211) (lf 123155771768860))) (node (node (node (lf 1695919) (lf 128649974464552) (lf 1695919) (lf 1695919)) (node (lf 1597507) (lf 9150566950839874437184) (lf 1597507) (lf 1597507)) (node (lf 1044961022799544484) (lf 127555697999976) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3375481)) (node (node (lf 972878685320429716) (lf 94564845568044) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 128106595131529) (lf 1053958868151615572) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726117) (lf 8560262135479863541828) (lf 15906726117) (lf 15906726117)) (lf 105562444922938)) (node (node (lf 15369281699) (lf 1116992771199549494) (lf 15369281699) (lf 15369281699)) (node (lf 990909030104334484) (lf 16845766792) (lf 990909030104334484) (lf 990909030104334484)) (lf 7986798647) (lf 125353654534244)) (node (node (lf 3691405331) (lf 1026930672914726970) (lf 3691405331) (lf 3691405331)) (node (lf 9224371956933029609626) (lf 12349177992) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309863) (lf 7822320292945868685340)))) (node (node (node (node (lf 1597575) (lf 8634040082585348653084) (lf 1597575) (lf 1597575)) (node (lf 1107986675685277862) (lf 1117012562409111610) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123710025162959) (lf 111061412937802) (lf 123710025162959) (lf 123710025162959)) (lf 3342661)) (node (node (lf 117108525670547) (lf 123159530078248) (lf 117108525670547) (lf 117108525670547)) (node (lf 11953940565910847266820) (lf 8634031099575349706824) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 57731273269289) (lf 122057603154014) (lf 57731273269289) (lf 57731273269289)) (lf 3473791)) (node (node (lf 10478164998020038606868) (lf 8043735273822407524396) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13624713357) (lf 8855491115348650704982) (lf 13624713357) (lf 13624713357)) (lf 131407344681134) (lf 123158188318784)) (node (node (lf 58827831877675) (lf 8043735279319965663286) (lf 58827831877675) (lf 58827831877675)) (node (lf 9076770979996205891734) (lf 137999447965722) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 958557) (lf 774704901707366428))) (node (node (node (lf 11074117765) (lf 9150638988642703196188) (lf 11074117765) (lf 11074117765)) (node (lf 4094124075) (lf 7822320312737077985344) (lf 4094124075) (lf 4094124075)) (node (lf 1153045214564942040) (lf 118759068074072) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178841)) (node (node (lf 14429642899) (lf 128657893703720) (lf 14429642899) (lf 14429642899)) (node (lf 125908377182341) (lf 9150611991234194735176) (lf 125908377182341) (lf 125908377182341)) (node (lf 136355549880548) (lf 8781559997477323096102) (lf 136355549880548) (lf 136355549880548)) (lf 15033524264)) (node (node (lf 14966579355) (lf 8634058105779951190060) (lf 14966579355) (lf 14966579355)) (node (lf 16040845519) (lf 125359358787684) (lf 16040845519) (lf 16040845519)) (lf 974947) (lf 1053952273296474184)) (node (node (lf 11068532865973856059428) (lf 1026943872557416502) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15101272279) (lf 138001058676774) (lf 15101272279) (lf 15101272279)) (lf 210014640652382) (lf 8043600157037493141532))) (node (node (node (lf 10537246853) (lf 123157516566568) (lf 10537246853) (lf 10537246853)) (node (lf 174826644258870) (lf 8043744292016778559552) (lf 174826644258870) (lf 174826644258870)) (node (lf 1876069) (lf 1071965572093034566) (lf 1876069) (lf 1876069)) (lf 3391851)) (node (node (lf 10805747849) (lf 8412535047308448284716) (lf 10805747849) (lf 10805747849)) (node (lf 1646665) (lf 8634058127770183745620) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234498218) (lf 1044942878038360132) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 954863185889493046)) (node (node (lf 12013838499) (lf 9150638997438796218412) (lf 12013838499) (lf 12013838499)) (node (lf 51133264076869) (lf 1117021358502264934) (lf 51133264076869) (lf 51133264076869)) (lf 991349) (lf 1117010364392734806)) (node (node (lf 1071953480082866342) (lf 963875879145439290) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 51133398212635) (lf 130854232694894) (lf 51133398212635) (lf 51133398212635)) (lf 3326229) (lf 1080949679992553500))) (node (node (node (lf 1812111379) (lf 963875879145439272) (lf 1812111379) (lf 1812111379)) (node (lf 13356277955) (lf 1080987068757049408) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 101165808402454) (lf 61029942616103) (lf 61029942616103)) (lf 3473785)) (node (node (lf 1269787) (lf 7379562415175108132908) (lf 1269787) (lf 1269787)) (node (lf 1044945627757707400) (lf 9150639019429028773972) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1974509) (lf 8781695123058330501190) (lf 1974509) (lf 1974509)) (lf 15033491514)) (node (node (lf 15369281669) (lf 8043645207327418089526) (lf 15369281669) (lf 15369281669)) (node (lf 52232775720983) (lf 138003205914712) (lf 52232775720983) (lf 52232775720983)) (lf 16577650871) (lf 128652189450342)) (node (node (lf 12282388643) (lf 1117002666804314170) (lf 12282388643) (lf 12282388643)) (node (lf 6241869853) (lf 891794099207192596) (lf 6241869853) (lf 6241869853)) (lf 3244331) (lf 8412616103305648078876)))) (node (node (node (node (lf 1335443) (lf 8412697168098940895260) (lf 1335443) (lf 1335443)) (node (lf 1107986125593821334) (lf 131956428636218) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1008928926708973774) (lf 130852622237806) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3342663)) (node (node (lf 1220741) (lf 1117009263874179112) (lf 1220741) (lf 1220741)) (node (lf 14295802051) (lf 8412679177889687191624) (lf 14295802051) (lf 14295802051)) (node (lf 66527500738633) (lf 8781415882289246978086) (lf 66527500738633) (lf 66527500738633)) (lf 954848891969896476)) (node (node (lf 86322065875085) (lf 8634031084182186917932) (lf 86322065875085) (lf 86322065875085)) (node (lf 15906414733) (lf 123159932878938) (lf 15906414733) (lf 15906414733)) (lf 1657386792662171752) (lf 105562445234240)) (node (node (lf 1342130966965346338) (lf 8855392018564662329398) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 48934106603593) (lf 1130512368456482842) (lf 48934106603593) (lf 48934106603593)) (lf 761917) (lf 8043555121041219354652))) (node (node (node (lf 13221798021) (lf 864785690750451752) (lf 13221798021) (lf 13221798021)) (node (lf 3959775259) (lf 8412616123096857378880) (lf 3959775259) (lf 3959775259)) (node (lf 1153045214430691488) (lf 111063023550538) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3490139)) (node (node (lf 118209782145171) (lf 1080989262411497512) (lf 118209782145171) (lf 118209782145171)) (node (lf 1468220762355195970) (lf 9150639012831959007304) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1117024664621449416) (lf 8781541985277836836906) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 131950724382760)) (node (node (lf 12953329823) (lf 123156845871148) (lf 12953329823) (lf 12953329823)) (node (lf 6107619411) (lf 128657893703782) (lf 6107619411) (lf 6107619411)) (lf 13651122103079349665842) (lf 123159530496084)) (node (node (lf 95119232770189) (lf 1117015865104990262) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709622493385) (lf 1071947978631921702) (lf 123709622493385) (lf 123709622493385)) (lf 17248952545) (lf 8633895967397272535068))) (node (node (node (lf 1302667) (lf 1080963973643681832) (lf 1302667) (lf 1302667)) (node (lf 141300197695665) (lf 8634040102376557953088) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076771388835266596) (lf 1044957168468295774) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408241)) (node (node (lf 14563844233) (lf 9150404810258172526636) (lf 14563844233) (lf 14563844233)) (node (lf 7047028807) (lf 123159530225748) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 1044946176573243466) (lf 1941613) (lf 1941613)) (lf 123157517230134)) (node (node (lf 15235080355) (lf 954863182198292534) (lf 15235080355) (lf 15235080355)) (node (lf 102762974726248130400632852) (lf 138000118751274) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 991351) (lf 1080983766665396314)) (node (node (lf 132504104607917) (lf 105559961894970) (lf 132504104607917) (lf 132504104607917)) (node (lf 12765570287955625001034) (lf 1130534361642156102) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3277079) (lf 7896071240443822080028))) (node (node (node (lf 10403111059) (lf 105559961894952) (lf 10403111059) (lf 10403111059)) (node (lf 13624729795) (lf 8855464081656258527296) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 8781623039076013375510) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3219847)) (node (node (lf 1270064576834265106) (lf 1008911881190506540) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1663051) (lf 8634058128869695373398) (lf 1663051) (lf 1663051)) (lf 1941677) (lf 9328967738)) (node (node (lf 1324114369164140578) (lf 8633941017687197483062) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 65427317907479) (lf 137999045197850) (lf 65427317907479) (lf 65427317907479)) (lf 1693419988264583272) (lf 1117021359777448042)) (node (node (lf 12416491669) (lf 1026937269984591930) (lf 12416491669) (lf 12416491669)) (node (lf 1810651) (lf 891795198718820374) (lf 1810651) (lf 1810651)) (lf 3440941) (lf 9150485866255372320796))))) (node (node (node (node (node (lf 1106053) (lf 954848889755303964) (lf 1106053) (lf 1106053)) (node (lf 12349374612) (lf 117654589980730) (lf 12349374612) (lf 12349374612)) (node (lf 1810645) (lf 891797397742075930) (lf 1810645) (lf 1810645)) (lf 3211583)) (node (node (lf 46731190509587) (lf 123158724673576) (lf 46731190509587) (lf 46731190509587)) (node (lf 8338874188302428700867) (lf 8855491103254022799424) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498697) (lf 828755800259641370) (lf 57731273498697) (lf 57731273498697)) (lf 3473789)) (node (node (lf 711654513434574986) (lf 9150449846254446313516) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15772278987) (lf 1080987070233444438) (lf 15772278987) (lf 15772278987)) (lf 7449960551) (lf 900825487919087680)) (node (node (lf 100067236438150) (lf 8043681236124437119030) (lf 100067236438150) (lf 100067236438150)) (node (lf 119311441649815) (lf 1130494776001740822) (lf 119311441649815) (lf 119311441649815)) (lf 1153058410315186392) (lf 864776894657396764))) (node (node (node (lf 2483200005) (lf 1026943870812586012) (lf 2483200005) (lf 2483200005)) (node (lf 136902151184567) (lf 1117018059967332410) (lf 136902151184567) (lf 136902151184567)) (node (lf 1004422578034032798) (lf 909818393321357350) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342667)) (node (node (lf 14295408773) (lf 1026940568519524392) (lf 14295408773) (lf 14295408773)) (node (lf 13490495621) (lf 8634058121173113978952) (lf 13490495621) (lf 13490495621)) (node (lf 62129453998121) (lf 909828290939273254) (lf 62129453998121) (lf 62129453998121)) (lf 100064886702120)) (node (node (lf 990879889489084556) (lf 963864885103083564) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1062970471896088716) (lf 8634103167064992415834) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 141303419314353) (lf 954873081225707592)) (node (node (lf 1053937981860438154) (lf 8855401025763917086774) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1549304248486494280) (lf 138000119103530) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 2105581) (lf 8855211860285916020764))) (node (node (node (lf 13490004101) (lf 94564845453352) (lf 13490004101) (lf 13490004101)) (node (lf 4362575917) (lf 8043735284817523802176) (lf 4362575917) (lf 4362575917)) (node (lf 6913024067) (lf 891820487486259268) (lf 6913024067) (lf 6913024067)) (lf 3424613)) (node (node (lf 14563860629) (lf 819749694074175532) (lf 14563860629) (lf 14563860629)) (node (lf 118211393167559) (lf 963886875335639124) (lf 118211393167559) (lf 118211393167559)) (node (lf 61030076801099) (lf 1071964475265761348) (lf 61030076801099) (lf 61030076801099)) (lf 123156846141484)) (node (node (lf 15101075617) (lf 8634103141776224976940) (lf 15101075617) (lf 15101075617)) (node (lf 14698602707) (lf 1117024664016584816) (lf 14698602707) (lf 14698602707)) (lf 2056419) (lf 1117009265149542484)) (node (node (lf 1062946280693858444) (lf 1080963973644075062) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16711885013) (lf 1130525563669954602) (lf 16711885013) (lf 16711885013)) (lf 3195139) (lf 954848888547131420))) (node (node (node (lf 1695879) (lf 15032860712) (lf 1695879) (lf 1695879)) (node (lf 140750441873568) (lf 981890278728876096) (lf 140750441873568) (lf 140750441873568)) (node (lf 128108474179749) (lf 101166210973734) (lf 128108474179749) (lf 128108474179749)) (lf 3391859)) (node (node (lf 14564139145) (lf 981879282807029804) (lf 14564139145) (lf 14564139145)) (node (lf 110514274869385) (lf 8634103163766457532500) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194605) (lf 1071984267011932264) (lf 7584194605) (lf 7584194605)) (lf 1053942377691824182)) (node (node (lf 55528357437477) (lf 100062403706934) (lf 55528357437477) (lf 55528357437477)) (node (lf 990910679573217476) (lf 137999716253732) (lf 990910679573217476) (lf 990910679573217476)) (lf 974935) (lf 131956428824688)) (node (node (lf 131954281685164) (lf 963880277192015930) (lf 131954281685164) (lf 131954281685164)) (node (lf 122610245001371) (lf 1130534363252768862) (lf 122610245001371) (lf 122610245001371)) (lf 3490077) (lf 8633941003393546321948)))) (node (node (node (node (lf 1597573) (lf 8043744272225569259548) (lf 1597573) (lf 1597573)) (node (lf 3691307031) (lf 119853613269050) (lf 3691307031) (lf 3691307031)) (node (lf 6376087639) (lf 12349341832) (lf 6376087639) (lf 6376087639)) (lf 3547567)) (node (node (lf 1220755) (lf 1080973869248479272) (lf 1220755) (lf 1220755)) (node (lf 55531042021381) (lf 1008922878185996360) (lf 55531042021381) (lf 55531042021381)) (node (lf 62129454243881) (lf 107763951992900) (lf 62129454243881) (lf 62129454243881)) (lf 3383707)) (node (node (lf 981871590588432522) (lf 8855337969871575646252) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 129206509461699) (lf 8855464093750886432854) (lf 129206509461699) (lf 129206509461699)) (lf 131957436268718) (lf 963875882702389312)) (node (node (lf 1333122667058085924) (lf 8855337975369133785142) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 9076798002144061571270) (lf 1130514567211335702) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153058409375531192) (lf 123155771621404))) (node (node (node (lf 11074084997) (lf 1117015863360159772) (lf 11074084997) (lf 11074084997)) (node (lf 2039993) (lf 1080992560946430010) (lf 2039993) (lf 2039993)) (node (lf 123710025179297) (lf 1044928581165973546) (lf 123710025179297) (lf 123710025179297)) (lf 3490133)) (node (node (lf 152837888065559) (lf 1117012562409111592) (lf 152837888065559) (lf 152837888065559)) (node (lf 15369674949) (lf 1117015866312949832) (lf 15369674949) (lf 15369674949)) (node (lf 136904835899593) (lf 1071957877524906022) (lf 136904835899593) (lf 136904835899593)) (lf 109960491499560)) (node (node (lf 10805829783) (lf 1008926174841880620) (lf 10805829783) (lf 10805829783)) (node (lf 16040714443) (lf 8855491117547673960538) (lf 16040714443) (lf 16040714443)) (lf 1153054011731837104) (lf 123158725189704)) (node (node (lf 33538124898341) (lf 981884781170737206) (lf 33538124898341) (lf 33538124898341)) (node (lf 14564384981) (lf 138003608764510) (lf 14564384981) (lf 14564384981)) (lf 974959) (lf 7379517370382741323804))) (node (node (node (lf 1400971) (lf 900819985864507432) (lf 1400971) (lf 1400971)) (node (lf 532539) (lf 8634031095177303195712) (lf 532539) (lf 532539)) (node (lf 15369789603) (lf 972886380290703430) (lf 15369789603) (lf 15369789603)) (lf 3359079)) (node (node (lf 12416376969) (lf 7896026213243641315372) (lf 12416376969) (lf 12416376969)) (node (lf 963880284776317062) (lf 1008926177526235220) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13355938164705535475754) (lf 1071975470382039128) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 100064886734902)) (node (node (lf 2886000675) (lf 1080958476085936172) (lf 2886000675) (lf 2886000675)) (node (lf 14698569875) (lf 9150639028225121796196) (lf 14698569875) (lf 14698569875)) (lf 1859763) (lf 1026938372113596502)) (node (node (lf 11745452199) (lf 9150666024534118629430) (lf 11745452199) (lf 11745452199)) (node (lf 16711885001) (lf 138002266783818) (lf 16711885001) (lf 16711885001)) (lf 3482023) (lf 1026906483658801180))) (node (node (node (lf 927837191354269830) (lf 131948912001064) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 4765294659) (lf 1026943873228505152) (lf 4765294659) (lf 4765294659)) (node (lf 1062975421309026468) (lf 130854232883310) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408249)) (node (node (lf 972878684649324680) (lf 1053936877918699564) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 128107668906121) (lf 1080980466318491732) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941739) (lf 8781560015069509140550) (lf 1941739) (lf 1941739)) (lf 109960223064122)) (node (node (lf 11611185285) (lf 7379562420672666271798) (lf 11611185285) (lf 11611185285)) (node (lf 990910679573102740) (lf 16845832328) (lf 990910679573102740) (lf 990910679573102740)) (lf 7986667575) (lf 1053967666459263076)) (node (node (lf 1499315) (lf 109958008471610) (lf 1499315) (lf 1499315)) (node (lf 9224362949183415074970) (lf 108861047504966) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3408169) (lf 7896107269240841109532)))) (node (node (node (node (lf 1204363) (lf 8855401011470265925660) (lf 1204363) (lf 1204363)) (node (lf 1107986675685277846) (lf 125359358771258) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123710025162911) (lf 118757994332248) (lf 123710025162911) (lf 123710025162911)) (lf 3162439)) (node (node (lf 14295408787) (lf 116555078336552) (lf 14295408787) (lf 14295408787)) (node (lf 13490495683) (lf 8855392028460266979400) (lf 13490495683) (lf 13490495683)) (node (lf 66528037642341) (lf 127555698163816) (lf 66528037642341) (lf 66528037642341)) (lf 85771235426332)) (node (node (lf 1279072875734867988) (lf 1008922876306948140) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 14832722061) (lf 9150639020528540401750) (lf 14832722061) (lf 14832722061)) (lf 1974385) (lf 1026926277217255488)) (node (node (lf 1342104577746755618) (lf 1008922876978036790) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 9076798002144061472918) (lf 1130494776270176282) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 958525) (lf 7084324429206577840156))) (node (node (node (lf 13221601413) (lf 9150666010240467468316) (lf 13221601413) (lf 13221601413)) (node (lf 4094124059) (lf 7896107289032050409536) (lf 4094124059) (lf 4094124059)) (node (lf 1013431976714764448) (lf 130853695979630) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3277145)) (node (node (lf 12282224791) (lf 131956428636200) (lf 12282224791) (lf 12282224791)) (node (lf 8412670170696942895236) (lf 1053952271081848904) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131957033566408) (lf 8781623047872106397734) (lf 131957033566408) (lf 131957033566408)) (lf 125353654517800)) (node (node (lf 14966579351) (lf 8855419034664868462636) (lf 14966579351) (lf 14966579351)) (node (lf 1728595) (lf 1053967672163516516) (lf 1728595) (lf 1728595)) (lf 974931) (lf 1080973871060746312)) (node (node (lf 1351139265865949220) (lf 123157516959798) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 136903762043081) (lf 1130514568285077542) (lf 136903762043081) (lf 136903762043081)) (lf 17249018097) (lf 1008906382558543900))) (node (node (node (lf 11610988677) (lf 1026920777309929512) (lf 11610988677) (lf 11610988677)) (node (lf 1581121) (lf 1008923977160769600) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 1044946173352017994) (lf 57731139018789) (lf 57731139018789)) (lf 3441003)) (node (node (lf 12416458901) (lf 819749697026965548) (lf 12416458901) (lf 12416458901)) (node (lf 4899528773) (lf 8855419056655101018196) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023324234301610) (lf 972886383511928902) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 963870384875814966)) (node (node (lf 15235063971) (lf 9150666019036560490540) (lf 15235063971) (lf 15235063971)) (node (lf 48933972254741) (lf 1117024657037197414) (lf 48933972254741) (lf 48933972254741)) (lf 958565) (lf 123159933149274)) (node (node (lf 106114751783085) (lf 981890277923356730) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909905995) (lf 138004682702958) (lf 52232909905995) (lf 52232909905995)) (lf 3162391) (lf 1116978477548388380))) (node (node (node (lf 1812127763) (lf 981890277923356712) (lf 1812127763) (lf 1812127763)) (node (lf 13624713411) (lf 1117015865776078912) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 828753600967917590) (lf 57731273252903) (lf 57731273252903)) (lf 3506553)) (node (node (lf 50031738724379) (lf 7822284272944942678060) (lf 50031738724379) (lf 50031738724379)) (node (lf 8560262138234951729288) (lf 9150666041026793046100) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175177901) (lf 8781695132953935151192) (lf 16175177901) (lf 16175177901)) (lf 15033524282)) (node (node (lf 1026915284114751620) (lf 1008911881861595190) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48934106488855) (lf 138003608567902) (lf 48934106488855) (lf 48934106488855)) (lf 136356019486902) (lf 131950724382822)) (node (node (lf 12282388627) (lf 963886874261880890) (lf 12282388627) (lf 12282388627)) (node (lf 6241820701) (lf 972858892500008980) (lf 6241820701) (lf 6241820701)) (lf 3260715) (lf 900805694226759708)))) (node (node (node (node (lf 1597587) (lf 981870487519576092) (lf 1597587) (lf 1597587)) (node (lf 12953526455) (lf 136354475212858) (lf 12953526455) (lf 12953526455)) (node (lf 8265145767599913156766) (lf 101166076723236) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3490121)) (node (node (lf 14295408773) (lf 981902372551442472) (lf 14295408773) (lf 14295408773)) (node (lf 15369543875) (lf 8634040106774604464200) (lf 15369543875) (lf 15369543875)) (node (lf 66527500738601) (lf 101166882275366) (lf 66527500738601) (lf 66527500738601)) (lf 963856091224653852)) (node (node (lf 88521223348365) (lf 8855392013067104190508) (lf 88521223348365) (lf 88521223348365)) (node (lf 129757137682628) (lf 1053965472737607770) (lf 129757137682628) (lf 129757137682628)) (lf 141303419363561) (lf 1080969472745799744)) (node (node (lf 129204361732267) (lf 9150539923744552026166) (lf 129204361732267) (lf 129204361732267)) (node (lf 66526426882133) (lf 1130514567479771162) (lf 66526426882133) (lf 66526426882133)) (lf 1711431637323710524) (lf 1008900885000323100))) (node (node (node (lf 1122439) (lf 900814488306286632) (lf 1122439) (lf 1122439)) (node (lf 11584825526706189451290) (lf 900825485436059712) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1859683) (lf 118759604944984) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 7896026205551422750854) (lf 1117018059967332392) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1468229558448218178) (lf 9150666034429723279432) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1925227) (lf 122058140155998) (lf 1925227) (lf 1925227)) (lf 136348770959400)) (node (node (lf 15100813471) (lf 1053965469650599980) (lf 15100813471) (lf 15100813471)) (node (lf 14430150867) (lf 131956428636262) (lf 14430150867) (lf 14430150867)) (lf 2056439) (lf 123159530528852)) (node (node (lf 97318390243469) (lf 1026920777444524086) (lf 97318390243469) (lf 97318390243469)) (node (lf 136904298930389) (lf 1130534359494672422) (lf 136904298930389) (lf 136904298930389)) (lf 17248952513) (lf 8855256896282189807644))) (node (node (node (lf 1433739) (lf 1116992771199516712) (lf 1433739) (lf 1433739)) (node (lf 141300197695649) (lf 8855401031261475225664) (lf 141300197695649) (lf 141300197695649)) (node (lf 107598678076773038304034852) (lf 1071984263790706792) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3441009)) (node (node (lf 14564139157) (lf 864785690750566444) (lf 14564139157) (lf 14564139157)) (node (lf 5973286981) (lf 1053965472334954580) (lf 5973286981) (lf 5973286981)) (node (lf 7584194667) (lf 999917876880851032) (lf 7584194667) (lf 7584194667)) (lf 123157517262902)) (node (node (lf 12013887651) (lf 963870381587251254) (lf 12013887651) (lf 12013887651)) (node (lf 102762974708232082422267924) (lf 16845471880) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8121147495) (lf 125359359058020)) (node (node (lf 105564995961004) (lf 1053947873035026490) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765570287955625000986) (lf 1130525565817438282) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3293463) (lf 8043645193033766928412))) (node (node (node (lf 12013756563) (lf 1053947873035026472) (lf 12013756563) (lf 12013756563)) (node (lf 14161600707) (lf 9150611986836148224064) (lf 14161600707) (lf 14161600707)) (node (lf 108203214755541699262988326) (lf 8781695096670051434518) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375485)) (node (node (lf 87421711769747) (lf 8412580083304722071596) (lf 87421711769747) (lf 87421711769747)) (node (lf 58829979607107) (lf 8855419057754612645974) (lf 58829979607107) (lf 58829979607107)) (lf 1957999) (lf 128652189450298)) (node (node (lf 100617059360931) (lf 8855301946572114755638) (lf 100617059360931) (lf 100617059360931)) (node (lf 103367511432038939215151174) (lf 16845635724) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1693419988264583256) (lf 1117024658312331376)) (node (node (lf 12349489316) (lf 1053958868151468090) (lf 12349489316) (lf 12349489316)) (node (lf 14832853149) (lf 909809597228335126) (lf 14832853149) (lf 14832853149)) (lf 3457325) (lf 7896161312436369653788))))))
set_option maxRecDepth 524288 in
private def p25284 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f8a702c5a50b4210e470d8baf175937fe2a5853f043a164c5b48b610842387a5e3c1cd0a9614fc10e85a50b462dac5e28bb3171200fc1078bc7066637f670a806e978f2e242c9853f0a92382c5e18399178e0dec1ec89a0871b37fc1c6819c975f0f645d74bab847a2eac26485b31c0d2eae2d285a117ce0f6421c8dfc871b37fc7148e0501920e32311c4c90c450e367148dff1c0a0e340678bce871b37fc7148dab071a08f42c88bb1099228a45d28479175536ae7158daa9c632ebc1ec8dfd8b2637f2716c4c91c0d38162c9859116d22dcc5bd823d09922844210838d1c0a2dc26ffce091c5a37fc0648b629bff0cd47168dff1c6203245bb4e319c5a38a41ec83350b4a164c2d0823d1416033421a4e2d9c5a2e52717cdf300dd38b67048e29066a2eb4715cbaf047a16842d2843907b2386a714cb6b01922e9a711ce2317250f5e1eb83d31a3d389e21783949c4b109c21183b50729388e2648b889c432f2423c8bb29be716942d18e1c9bd737ac6f94e1f847a083c4b04dfb8b2616445ed8bc717ce355c11e8dfb17bd387602580510649386e2c98a0a834f07740d34e19809e07240374e179bc20c9270ac04b0649368e2c985910627014418946238c46141451746239b4628aa2f9c20f0bc713244b440018bc617cc31180009c1b16447064e1386620cd45ee4e118d2216d2707c33100dd38360e985149c170cd4704c5911bc5381e5dc8be70b222f6c702c479145137860e48de09c0716cc5f04dff81962f3a6eac32f0a2936ae5f08d938b662f7a5c8cb9107b22e3a001cbe707b2364a000c0010005364e2c985911b252e8e6ff8bc884ab061c0ef820904ae09520cecdd51b562e8a001c4c90601000611e8001000603f417f819c9c030a7c2374dff8b662f1a6fec23d141537ee2648a109bf301a428a4df78b2228a2333c6830cce14f2425c24f109537d6128895e9bd709446f54df38b2637c64ba825313ad37be11082169bdb01ac03485910a2937ae2c98de9849e25826f3cdb313bd3796290850e9bc7073428a461d8c1218726f0c04b0b2206ec0d34ddf839a14a26e5c04f1b95182e30582589bbb1f8c12787ce9bb708f40cb4d91808636426eccdbf031a17c433a4dbf8aaa36fa6ebc24704b1372e2c88dca9bab042c6e88221021e152c29f82168c071a0c3014dd3837e077a6e8c10b04422e6a6d3c04b037e369a6e7c1470879182e338860a9b9b05941024dcb82b2073c0d54181839606026e4c57d1b6f167c33786830d0117c633185f0821736dc129810a9b8f14fc2a48dc5873203341c74db79b6636dc2c88dc5028e26e26e2cdb31b6e16846da4dc3818a370606082668217164437f8db31b6e08ac2c985a11736042c13345d18ba218ba6c8c1cb1b2136fe2ae857c9b7b08ac0ff4dbb8d2218ee341863a821704b40a0810a8ce319cc338462b8d0618aa6dcc099040136d611582669b67095c2c88db51b6536de2c889df1b6b094c2c8824f12f936ce12889689b63121468e4daf9b2a09aa087c133021d36b6026859300f604740864dab973213245cf442188422d8a6d4cbb708f22f6268fc53d0b3e347c3324d9988b614f46cc86429b4f00d402d45eb8bd619f42f9438d86620e326d2c04b0056016a6d1c5910a0628a26d0c32d084d0e362c9838d084d043e026810e9b2b012c08f8d948baf19ec2eb4d9d823636726cfc67d0bc5185e33d86169b3b164c6cdc04d0215174e33e85d29b331a3c3324d4380a2350a32ac6830ca9043e2c9810e9b2f0134087c07d021d3656019805a9b272f746ab8be09b2305440c04d8f84461622330c51d0b9f173c3304d8d809a043a6c5c331084d36261518d87880e0d9a0aec15b02ba154a2e8c5d10ced361605d8218822b03dc08a456b8ad60aec1bf4d8383de08026c0c5730446162a6bfc5730b76089c2c54d7d81760e520aac155004535ee0a9803502ed35e603684249aef08bc1004d75867e0ebc6b9c40901360da26b8c22b014208022bfc5550afd35be1fe85ac9adb15c41dd8d6b8b7635a6116858a8c5b19cc3164d678c5218e634786389acb12c42c34d63828a10f2318c68f0c6135860ed806e9abf151c6914d5d89de0ff4186831e9ab711a42d583669ab315641ce833906b5355e028832b04fa0c4a6aacd5105ba313a6a9c5b90b1d354617182db18a50b3602282cc9a9f186c6a6c65b0bb9352e0308067004535262ab845f1a8f167c32386730d0905560aa81570aa50e461c88d45808a0cac16642cb808a0cac1654d43865a0c4a6a0c571083934fe2948533039a0cd40374d3d88060c9269dc131083d34e62dd858e9a6f100c1944d3580c60522699c3c90b1d34c627e85ac9a5f00fc0244d2d807e0bb617680489a57096c0f24d29811e05a40114d27839a144a1cbc3970a860e42210cb7307b22dda20ec42100d61072692c17502da008a691c40b0b5934862cf86391a3f1a3c33f4d1d8aaa15f422d8d1b8cde191634186449a3306c42cf85ff0cc61a1a68bc5491a2b13f4689c4030b593446336868d8d1e1a32687c5b904520f342c54d0d95c20e7c5834d0b8aaa158c2bf4d099a12090412487d49a131fa412289e09a0f092412589049a0b1fa412387a69a070d0c1a280229a0305640e7818899ff0cf41ee4cfd94ae0e8451d4cfb93460e844c44cf989ce06c22bdc5550af5) (q (ReplayFast.packedGroup 6 0x12269c5c5000901de03b80aa8303010c0c044cb8b6e3592263c59109a906260218188830b010c0c241878086061a0d5c04f0355068e02781a2834b013c0d241a9809e06a21f5c59307d513162c884d887db164c1f643ef8b260fba1f4c59307d102fe02080be80b7012c02d44218b22135a1ebc59109b50f562c884d2821301340844107809a041a086c04d02190b3e02282ce85a30114168438d85fa0002165c27d05950bfe0218d0085df13e42d642d388a2008a15fc6630bfd08de2e08d12846b15c42c3413789fa0c7a087c04505a503e6098842681db108c212834707dd038627881c2816316a4132404992c2093c4ba402581860802001c6090c4d000600080251752000c0e580430002043c2a5853f057e000c02182210469000e0008003004b04b46ce80b08007000c6f08b7e80070004087854b0a7e087400180f502162eb45d384c91761000e2d285a31c2e0734000810f16ca00fc2d285a10b46000c012826703be07146d6802b01da0124175831e804b2d942a580db0409000e0e685a10006099c6e98b7e800707342d285a30456374c192400180022d8c11b8b9480030bbc00080030a9614fc17f802501c2032410b80f9026e2f5a07cc1d30086152c29f82be804b000417f80f900490bfe07c8b6c847305440cdc1d30307010c0c14137826e2f3a07cc0030086000407c82ef0336152c29f80c901c2085c11ac1cb030d066e11e81cb008616445b98b7b046a132409886ff1c1e2dc41398b7b0992072c1c681df035a066c2fc863f0c4a0c0207cc00101f2000c00081cb0086152c29f82ef0472032407082bf842e061a11cc23916e202c4139823916e20bfc5bc82dd047a072c2c985470b4616441c681df1ba606b45b3846b029a376c2fa866b0c320afc28a8335084221942448a0c871b096c5b742ff839616446f242ef800600046e58b6b01c22f0212ac50713b903460a8817680032ea45d682ff01a2000c5b283d70396010c2d285930a7e16842d1854907aa14a45d880010cfa181c12a81370306003402482ef087a107405d838d07290f5e6e58ba684ab08f40e5804303ba09521eac1cb008616840f28267044a061a17fc0030396164406883350a2903460018dcb05fe2f7c5e2823d1c062dcc5ef85a50b2614fc2d08549047210e4505840f14060e3c068839885ff000c2d085a50872372c7188ba684730ccc706423781c22e6a0cec03f005e012209cc24f12d504de2c8823d046d03e65b980e1179d00962d080e104c9000e0018b6d004a03845e640259752000e01280031bda06746f08b7c800700941eb800317c216cc5ef81311759000e07c80250006152c29f8239043a0f5c09c8136846f13246f3413987aa018c2d085a30b2202c401582ed0a5208dc11e86230b42168c29485a5177e2e4c5f4820f12ce25ac18f848d05ce256a001c54b0a7e08e410e83d7026e0ae4012813901f22e8c11e82ff0b2616444b489610992000a1ebcded004908ee425884c846f04c45d341a7879610f209bc53f004a01ac704806900ba152c2c88237176e2f846d48137043a2e3c1078967138a08f41278503178a25ec0d389c6826f04dc6c94237804a01ac704853f0a9608e410e823b026202c46f08bb1046e2e9410783d7047a2e2211bc591046e08f42f143d596d608f41ea423b847200940358e090b4a168c11d8e17174508e6012806b1c12152c29f85a1025e04dc11c80cf042a099c5d78dea871b004c00682ed85d2012211ccb7b046b16cc5bb4025804a03e66f080b18b4616941924025871a08d40ce823905da152c29f821d0b26164411e8025176e2e3c5f0814f00ee083c4b485b30a0e2f7c0be8331084e17b41b8863f0bbe02c2012c23d0572152c29f821d0b26164401284c501f2284471184c9041e2efa07cc2b9004a164c07c8423084e0dc41c184c7177e2e1c00080770cfa176405644c7847a16942d08591041e388c5c58db313be096c21e44c58a9614fc10e82b9066236ac17fc0f91bf637ac2d9825b17ad03e61ec8b91041e2ee2012c23d0b261644367896112d20f6471184c905fe01dc5df8be71c26053c2138371016217742ed865b0cd6172c2fb85e5000a065c07c8025035a044402d8b8285db14fc11a8239033a152c1c6821d047a0bb45db8b8f17c236a4107896685db08e411a819d0a9614fc1c6821d04760bb42c9853f0a9238921edc7ab04a21f0a176c23d07aa0f6c176859107ae2efc2648db3176a096c4ef43db847a0f541768ba507af083c5c68b931c4611e46fb42ed80ce16942d1859112d2259c2648bbf17ba11dc192831f17d200ac17643d58b222da45b085f316f508ee11e854b0a7e08745d58be307b238b45f34239846a06742a5853f071a08745e28bb31712083c11b8b6b007e16942d18b8100560c7c1738048846f2f245ae85930b222f0c7108967135e271411d823707b60f542d784c70982347a11ac54b0a7e0e3410e81cd178e2e7c5b18b99007e08d41998e2e846b2e5c5c2820f1ba2132c2628b5b0b2614fc2a48e0b173a0e645d0837b12be26842d8823504720f5a5e3c38d178e2f640228333039a16942d18dfc97b3152c29f821d1c1637fc2a4853f1c160e6411e8e0517c62e445ed8bb717b22f7c107837b12bd2f8e6f581471c352f6e2a4853f07322e441ec8bb917b6083c4af837701c6) (ReplayFast.packedGroup 6 0x792717c171038938b628984209c5716ac025804f03ba070a714c0f7032a321a703c22b1c0d38962a782049b8716a46e14e21893e125c35e476f8ede1394270877a8edf1dbc26f877081a7382c70280d31907094c34c40d39c0a38840698e25019a320a712c01700ba02fc70b8e051c47094c36d4e219c0a388470dc2531c3538867108dcf8b82373a710ce051c3f094c36f4c8381ee01346414e1580a2013c27184e91c2a1b9a70dc24f0da1385e028804d068e0fba091c1410245385632086e09c2705041334e0f809601342028143024d382e025804d1c1e03047054e0f80960134091c099024538362e8835c9c17102c0944e098ae2162a703c1e9040138160e786cf8d9e170437b4e0380be0782316c62d0a792ee65dc835a96d315545b446cf8d9e073c13381470ded1b3e367822b04a21bb20e7c6ed04a21b3a0acc1cf02b2060a6ffc1cb1bf537f60af81610aa537ee0a881829bef10bc21242c184e611e41604ded813a081a6f5c13100dd379e19982d09bcb07240dc8de182a6068a6edc49d092e2ae26e9c4e5046537462458491090a2aca6e5cd1b0af936b60208dac9b7714742e786749b6736ec1ef4dad808a0e5a319c0290c6536ae27784c69b5301fc6c64d9d807a008a6ccc4f908dd00360368183001a34ba6c9c13300fa02fa1c1c38306630cc41684d6988160164095420b8a8a082c6bb4d138a0a123c28e4d098d1a16d22cbc3cd1aa5082e68985730ae2156c2a2822f1a5202840ff816504163424120824504861f6c3d687dd0f2e07ac19c81710f0e1f8c24485969a130f6c0b2822f0b360924125895913aa276446f83cd1aa605c4240886113b605ec22082330c86173423f847d057614144e884b11a1135963e3824913a508ce220845a841708cc12285bb045e02841058d0713f5082e2ad85731a2608bc2a281ff0b7608cc122824b1aca35a42b8820b1406356e0a38d5a9ad3341c4b1420b867205a40c2817102ca08bc6ad81470182219c50b817b0912165c1058c769acb16ec68388e89ab716ec13342338b7608bc11982669aab11f46a2c5cd0c8508ce2a28d29045e344c0a3813d01b21a3c24087cd0a8a028469485730466094c3d842338a8a08bc0ff8d290ae615c42ad823304a61eca119c33904860594129879302e21ee411985978b36165c696c4411b31344e2b985451a26091469482530f75344e2b9896704a2344a694c22f1b71344e4ee85bb045a2864683c14704cd34162dd85ac9a0310042d64be988022d825f3c40106cd2f8e2b984ab17c316dc2c44bdf868e0faa5eec07b020d2f6e2a28d76978b16ec5e24bd98a7e16b25ebc3670a9a11a25e7c3411b112f261a08366978f13ac2d64bc5845a099a5e1c6050cad2f062db85ac975b16dc5d64bbf8a9e11ba5dcc5e70b8d2ede2dc85ac976b08bc2c54bb38ae235a25d8c3fb06820da25d7c30d0d0d2eb62c885ac975718ac32284590a720d6a5d4c2891ab92e9e1a0836c974b05c41024ba3895a11a25d0c05906512e7e1158206972b0ff42ae844b061a0fa45ca83d4973b15d41cc4b9b8aea085a5ccc2a906dd2e5e2de843c972b13fc20685b497270cfc1b44b91855e0dba5c7c1ef04052e36157846e971715d405d8216971316f42d64b8788960f525c2c5c1028a099a5c1c3fd061a0fa25c0c2a91ab52dfe22780228c5b18b41ae4b7d8aba15fa5bdc5bf0b592dde227844d00452db61a083e896bb0fcc5ae4b6b81be04922f4c5e90b3d2da66db857a96cf19c42bf4b63888613425b0c5c10b592d7619d83e296b70ff41f744db88fa177426d49c5862609dc69b49af880a04aa20cc419068e0fa24afc13300fa041a426c4fd064d10ee1e58437887616a421b484b80fe041a347cd391aa60522345c0311a591a2610780aa8d0f0d1c1fc841107d1046603d812d0232041a342c17703e20802320c4ed0c8102060838d9b01020fa2169c45305a51a0e02581288d030a0413f85528cff100c18f426184c216b212ec25d0b5919f619d83dc8cf707bc0ff467383c219ae2df82668cd3149c2d6452389ea148c2d6466589de1312331c44b08d1196e0e6852103c1196627a85ac8ca7101c2d6465189ea348a1d5c3ab067e3622327c50900dd192603c80be8c8f086c15b46418896131231fc4eb098918f620383688c6f0adc27c8d3c8c670d5c045462f866609d4166462789ca1712312c4ef0b5911766a3845c8c470a9427c8d5f08d1188623382b68c3f09d415b42798806052210dc27b04f2154a109c2130a8a086a30cc27d1a89185604e8d288c1f12046aa42ed808a0bb222ec55708b90d7e2ac835e86c715641b143618ab20d821aec55906b915f62aa857c8b0315542c0435b8ab20d6a306cd071a0918261238cf888bf155c22f44598aae116222dc55708b5181e33986508c0b19cc32345c58d0617122fdc6830bf5135e33584d689a719ec26946018cf618822ffc60f0c1917e630786048bef183c30045e98c1e17a22f9c6410c7917b632086328bcf190431745e58c82187a2f1c6410bcd177e33186588bbb198c32945db8cc6192226cc68f09b11736347864e8b97182430a45c98cb618da26ac67d09a9167e345859e8b8f1a242cf45c58d02167a2d8c67f0b3d16be343859e8a7b1a142cf44db8cd214f226cc6650a7900162e6800489af172400244d58b8e))) (q (q (ReplayFast.packedGroup 6 0x1bd2739cbf11cde31743b48045007e1cf41d18c4f1ce3011401f80df187539be0508bf197e2011401f8bf49cdb083c36e4e6b9762109a5f8c03f17e62fc40728bf785b62fda734c44309c2116a33bc54d0a820e522f2c5e50ced399e22084589ccb101c5c94621802a001c31041bf88ce06fc0bb4e618aba16d2726c30d07a939261f38422974313f45d04c5d9c9a31747248585008a00fc1dd8e610e95398e032803f03ca30c2730c763057630ea72fc045007e397661d82dd188530662128c189caf011401f8c1b05ba304a659c6b30ec6393c6594c5d9c923174726806700c60eec2124e499cae39341178e451cbe392472e4e5f879e393272bc22d1cad39761e786d29cb713cc2344e579c8a39341dd806700c6010c7278e5686ff13a41bf4e5983ba09aa72bc425195539562b9822718d13176022803f18a20b7462e4e5389f616b2728c33906b539363598e53045a38fc7288e4c9ca7010401f822f01e203bc04c8d349c7f15cc1118e3e9c9b010c7268caa9c97019c03180450082109472584229ca31b740bd87629c9f1b743b1817b0d6539360338063008a010421284230ae2392e1a383949c9309443824e4798d215142dd826701b235da722c0430082084a721c4fb02e239065df81fe9c7f010c02081ef043132ce0228043092a0aec6594e3d84de0b6415e4e3b9a960b32199c333059903f61ec80fc8a630a142a9452d8a5a169c2984e39823a2f7220cc3fd060a106271bc66f0c8a116270dc5750aa538561468e1388861162705c2211b0537de186832699bb15d41c74c8983e6025c1024c638a021114266474589fa01640e146e985360ab401146e789d2091c0b381b68c870f045d8443f8456048c36786b5087e190c37486e50e8a1b84373804b009e318c6e946e78456048c36786b5087e190c37487450dc2139437286e70ef719143a9c65d0a391d1670281228dd3094c367465f879e12da321c5bb0be6014402786e90d7a1ddc0f5817b0ada38143b885570c86110427886d9084231a42c584ff096e0edc1e184db0ea60ce43a246438be61dc43bb804b009e1dbc32f864318c608ca32fc7770ef611142b686bd02f61734288c50708f910fe09185f3087e381425a443f8d6a017c00c8189024617cc115843f0dd21af46fb8776887f1ad409185f304560144025804f1c163224288864109e2131435b81c5084210fc272816509fe147432f845a8a231ae4030805f0d7614442808ce69913322435a81230be608ac030805f00a2013c7098cb919ba15f433786451c2a14443ba84c919cd3856028804b009e190427884c50eda071421f84e502ca116a709c6b500be00640c481230be608ac0308051009e37dc70a85110c82384c27286e09c2b017c00c81891bee1b9c6734e138dce0144025804f0c8213c437081c502ca342e28e8dd30cbf181432f46e780a2013c27f85011a161b9a705c6b500be00640c4822b0ef21bac35f8df782f632b2685c4f108411cde3bc848f0d7d1ad624081230be608ac35a86bd0eee124c24a877f1a161cda35ac6b51be7129424586b88d6b12041158df30d7e1ae42dd848d0d5e34cc35a4df3890208ac253848f0ef21cc4685c3cf1a7131a62dd858898c7059427e81c48247048c115805f0096078463441238246381c37b463780a2012c00d80090c6e0c8236dc4f9056d1b66030805f00a2013c2a08e1a8dab100c2e086248d8311ac34cc54f03fd0dfe0b3845e824f08ac2dd8e128247094c36f81230dd608ac6f9837f080616ec093869901ee38dc36045ed876638221bfc5bb0456018402e8051009a1b6c1fc868707da0fbc2a1858b1bee099a091c22b1be6014402685551c16090c09182531c2a1a6436f8e390daa0fdc63186db07f21a1c1f683ef0db2103419b8561073e342c2d885c50bda1a34337837f0b6a15ec23986e498c703dc025804f009a100c71786e7032a318a703c4031c0d38e62e084c108021b6c07b8e37809e013464381950c4a1b9a71ac14704d538ce2e0822b1a0d38be028804b09de0c921b0c539040e02141b04e2b8bce0d6a711c4f30b59387e20583248247012c02681229c3713141eb84eb0a25385e2e2866f0b01342e12185550cee171c6858e149c17094c3604e0789ea3872702c04b009e13ec7174dc3877a0d9a2f9c04b009e07742f94127809601340934db788020ea45c94c898ac6157c3724b6796ce14f2641c06100ba01440268e17084a0fb25d9c55517653196221845a976736dc2fcc4a50af9049e2028145024d130e19d835c8983014402683fb06820fba069ce051c36034c702801700ba02fc2fc84c3077613022fcc5bb0981130e702805d002e02fc06984c28be713dc0e1459f8cc216ba261cbb30983094c37543e18b5e176c22c40d387c2381470580d3190609141f884c11b86381c2cf82530985167e02e80171c3e02fa261c55500a2013c36086a71c2a16bc2cf85db0bf208fc0ca8e350c821b84372848502ce08ca260ce1b1c090f860698e0507c238ac70d43e181a616ac0278e051c16320c12283f10aaa018402f8051009a144c2108e3307fa388c71a8c650982322426185c70be616cc1f044c1898213242e3859f0be617e411f853b0b660f7a632c04d0096319271ac2530dcd38ce02e8017017e38147058c831c3f03dc71180510d0e387a718c1c300be) (ReplayFast.packedGroup 6 0x2e562778b9484f3120c13c408b890a022a61ac56518b10e062b08380822b091408a4637880618da619c4e11c2930a61fe8df6983b12146ed4c198b7a14ca60ac4011b8510c609a84309743102c5d04c118b7e3962606c4031c5d302e26f8c629813120c6e94c018b7234ca5c3c4ed170d17b62dc85ec97f302647054bef805634ba5f6c33503a201ba5f5c3bd08692f76338857c8eaf0ee41cb42338912059c27482328397072c0c3418f8912059c274818f046619142f7475582a206123a4c44b09da11aa324c64901e505f60a7817c8e77359412082450fb51b6e12082450fb90e061cf833907011b5e20083688d3f15d416746598932196234ec69d09161294445469d9122123c55d46899aa2316a32cc4a7094622fa310c4830932125c55d45d9956a374455843898712362a2e9c15302ed14961a083ea8a1f04d45ee411587ea0452286c55d1a1113562df852e88630cb472444298b6e0d7e117858885df13bc228830b07a90b962de8e7085831434036850e84f311046e985051aa909760e5818284b700dc02d408b8abe110471b857c800f1cf41cf874a8007022c0018007008200fc16d8c00800f010401f8003000e03945fc414b881604aa013c40706d9004e1f9833b06b500162da8d110afd000e003801301ca10a4003801304b609e400082d501ca00fc00183c108061b6c72b825d1819000e04582ef000e004c12d827901ca0b941b883af05aa01cc0338065007e305472b82730c423024013814b000a187400182c10602307425f851485cb004c00380e5011600fc03380630e960dec60c427984b60c54009800701ca00fc5f542698b7e09a212dc00700260394605401381160b6c00941bf8ce236fa009c2ef010a010401f80eb000e022c1af8013080600fc5ba8065186a149412e4013807e0bbc042800701160d7c16b8c49007e06fc0218c2916ea083c0098c3504f209720dfc03f04b630d2009c2d5008601042d586db06d21b742a185510439001e04582ef007e001c00982d71cbe30e461882e5004e2fb40df8c1e85cb00fc16a82ef00822fec0398e7301160b5c61c82e506f6174c2ec8e5f0086308c2188621183e052c26a8273187a0c545f64431807e01045fd804318460ebc109820f0dad0b96172803f1ce6010c0208c41085e10c401f804117f6010c1078c228ba700fc177804117f601cc0218689184510c610986dc83c713d427e81e284f3018c205827886370ff419242e585de0214090c041007e03a2045c03f008a0bbc61d82e50116304a084c1bd00b5022e022803f0116039462740fb8aea0872045c03f008a0b54031839b01160d441ab83a3188e042407d812108060524118876882431b6c01f804516e216b412f8d35086216e46d687548213022c1a88045007e0d5c62382d508161b6c022803f16e2354412e8c32811700fc02280410736021403180110cb22fbc0458c07021203f608d80ea811700fc022804117fa021432c8bef073601cc5b88067000e02b42ec8d9f0116016c27e80fb02420c6c2e9873b0e920dbc07b8315189a03f42d68c51086234ea2e9c4fd008a01041cb85ad04be10c469a431b808a00fc18d831d85be311a090c69f1cca1a7207dc03f00820e6c04280ea811700fc022804117fa01cc05685d90ba6367c5f7839b010a044404580fb0052311c18a8c4d07b23144075831d007e01145b8806700c604842d68431084519661cd804500822ec439d839708221cf2172c2ef007e01140208bfd010a0b541b882e50cb2313c1ba82df18a2311c3ab8403008a00fc5b8808500ce018c2d68e6b0db51d5e020803f086203aa32cc03f008a30ec0728c128bcb16f420186588b0b11a41bec54d06d90b9601f8045187601045fe8c11189e0b942c2822919650b9601f804505de01045fe8c11189e17941be8371010a0b541e8876905ca0a24203836d06821d5a172c2e509521aca2f2c045007e0dc40338063084a3142172c57b0bca0b92608c375074231743b44c0b808a00fc60882d718252fce5f88c4705c2314a5f8c2dd05ae312a292c5251a551bee7368c3a85df2fcc17780df17e110a6021803f1815097612e866908511b8e38d86fb049a1b8a62cc50508f5303e2e885808eaf103c3ab4bf3807e0bbc5f980d9181d305e2a2839897eb15842bf42ef85de10347398bf517ee305c2068c5917ef035c21b4bf5808a00fc5fb8bf486bf0b6c1af4c5985b610346d68041007e30041bd874a982f10346d68045008200fc6278bfd06ea1d2a1afc045007e183c62d42ef85de0d7c5f88045007e31647398c171cf210c46094c179ce6316416d84031cee00fc2188c169cf3100c73bc0d7087939ce022803f18760b6c61f4e7189ee16b262cc045007e316416d8c5085df2fc401f82ef01be3102214c06503c90bbe5f8835f1ce20b5401f8429085a0b5c06f83c116de0bbc61c4b7380ce00fc00a8da3071b0e345b94e719ce22fc2737c3f309851b6e00a80070db50bbe00a800705de0ada1afc35f17e2037c62e87690ec612441af839b0abe15ec336868d1ce6010c01f8c2308f216d2736c2d718710d7e737835e9a1315ec684866c86bf39cc62e8769007e1cf41d1835f06f30b5c624435f808631743b4873d074600fc6148041180239cc02282890c1e1604337862b06be0cdc1bc874b072a15d47364e75849e)) (q (ReplayFast.packedGroup 6 0x19a6334846a9ecf278c12989809ecb040c1f74f638542026c286cc89040a07c401142558a1a3d8c12982549ec725f4283897a84ab09544ef4f619b7e19b412782510d1a25a474f8966812b10246818023012a0da25c4c40517113d7e0958129027636327aec251049e258a6c2c5751b093d6e02c8e1e9eb302641034df5849e37d27abca7714920e8c51d4f55828610da7a4cf490b013d4e7a68f518b0219bc31580131be12b3e1d189e695872b0c2078ace9e9f0944127896c9e9b25c47a5c25313a53d26128866f049e18ac4ae801312c13d1e12786ee9e8b10145db45698aba15a2426c40b10993d0e34e888f1572124c55f4f4187fe0fa279fc6b309261d8a79ec34f07d53cee0b8846e837f06fc7304f39880a2d8279bc55d06ab155c6e5835518b93cd60a1843a938b271469e4f33864a27164e283031a852a7e79983a3073e2a7a799ca9507422b22798ca350742291208fcbcf023d3cbe19d83f30b613cb66c98124823f10141518d8906de0d0c79685a706520c7c08f8d43086d3cb6202843d086a047c6a183208d8b000c36244d183261342795c0d505e5134617e84d09e5309d416744cd88861332793c48716ad3c9624f88809e470cec19c8a549e43140c6dd85809e3f0f2c5cb4f1d828610f278dc33b07e6101407a83df16ba103417e843702360c82746c0df087918e62b98e8c8b6318e42d845698ace15a44d4464b851a12643254db38ace103c19e8db30b6935d62dc83c908792aa65548d7516012aa61d08eeb1551133e22284ce9e3309445324f1790f2094442a4f15881e248a789c5631e113c4614e836c9e1f00840bb4f0d892e3c2e0df8ec2835f140c0d74f09888613847844e859d0a116a77fc4e11dfd3c2624f8e9c9e0f13d419441af892e06ba632ce0d0b0106be27485570b3e147432e86450caa31940d78ef08caf195c7784d1b82ce346c2c04f05890a127c4594f0389c224d2780c4e909c2247277fc57b1a37346c63244cb8c8a18ac63284cb06b93bf612388cc9df7138424d877b18c9052e051805502953be63028c089def12c41184dcd81ea0492265c0851b990ede2b883b709953bd601c80d09de70edc2c64949893614724a3c94709be138c27089489de3110c267418f82f6063a777c4450ada1404776c17b08f9031606280cb81960492775c2a31d793ba6197853106253b9e47d816710ed39e62ab8e789dcb392422f4ee381320812770c3491a493b7e2738edd8916141475b4edb86920b141434ed9845636e276bc3490aa538be2818eb69c230bf4144831e9747088c6c146398c720f7a5b5c0a302ea0812118c3cf046234e22fac2290b19135e0728b6a89a71714708419789e62e8a0a6c14d09ae17d40cb41a582a60692149c4d30c220a4a549c5611c5d225e279847081f702ec07d4885912e12442498884912f2a4c254889698c7102c27c805518c53b561f98b229da7265c1d189889da30fcc5314ecf860a0c7a6b3c3f31acd3b367688ecf1d993b465618ae307422a3a767c39f07462a6a766caaf073a2c22765c4450a02133a5b3c55516cd07860e481e09d93140c2864683809a1a0a763c97f12fa302c4bd4ec580da07820d2c1c903493b0e2818e609d833b0459784e3126d3b0626f84e71269254e4a984e309be255a75fc4e309be236a75ec40901360f141b74ebb89e62f0275cc4df09c625021eec3dd081e295a75bcdbb1b7d3ad620785b49d6703d41f14eb19b4a0bd24a9cb5909ce25524a3c95309ce13944a34953969a13a44a94eaf9366094453640338066016a756c40f16113aae2078b009d530a246e54ea79a3615ea5eec49117ba3a1a74cc4e11d313a96197852c9d1713cc7454cb389ee32ca751cacf07ea200a0f1c1e30a59372e2708dcb1c2538ae27485c48c97192c7094c33851a30cc325ce2b0c95206e1fb881a9d430fcc58f481b87e6206a74fc5070aca16d274ec1671a393a6e2db84b10b1d3a6627188fe9bab377c6ea4e97865e14a274ac40308693a4e0ef852c9d23177423d4db18882157c6d84b7f88e211ac1598b7e9bbf377c2994de39bc614ca11ac3bb04692ee62ac8bb89d1f12746194e8d8792132a298c2830a613a2e2db84ab0a513a261cf8b009d0701b47414e87888a141c2664e8383be3a0a742cd1b0b013a0e197852e9d0309444ca4e7f86760ce457d4e7d873e204273dc39f160939e622184e11a8f351c22d4e778952124445d46578cae18147094e7387422c1239cc0030e711c1600187048e67000c3994e6d839206aa6fbc4e51bed397e00a8e5e9cd7182c2bf4b6389c22d8a72fc06706250a1614283129caf11142af86671c2939262f3864a9a4334845ae416182c2054c2354e378916376c0dfc1bf0d2538be1cf8b669c2b19bc2be4bdd8aba2f7432b4df7892e385a6edc5650a0a16d26e8cdd115e5374e5438505150137462828aec9b87140c2838b3e9b3f140c2838aee8d130d2c2a9460f8c1e1a226b3c33b16ba359c1ad4d8b881e2c0a6b2c4e114dd35662de84388c9319240784d55943a302450c4a27849e289a6a8c28d1ab134ee152846e9a6b0a9c1944d33856634ae0b9846e9a2312b415282f49a1304b40374cb383ba1352631c2b3065131762e28c598cde36fa625c2250425312626f8b50988f157468e469b80061a6a393c0030e4d2d3e5ac84e5169d) (ReplayFast.packedGroup 6 0x40c79e45b380da077a231c38f09e6112c0ef842383920734263441b8392068a20cc03d08d10fae44283a31556124c44343dd80d2077a1c7c141060716fc6da428584ee008a0eac22b1eb104064f583a313f502b644a817b15b901ce03980ac802b00542df84f3081616b42a58ed8806f368c0004015809613cc01b8015081202941b6854d06860d142378d2501972fe4001870504a21b4a062c3030d123b8200acbef09e600545c4814316c9005600a83eb006e13cc062828501960e6c7668f5708460d1c01b804b09e605b40d48419059a040423485410cee0e3c72580b51a4904061ff84f30b2616b41a3803708c2147c29383030eaa0754240804b07ba106430c8101081a106c7b0873900dd04061a383ff071e36b408040cb850a031400a83eb006e13cc21183ff0096059401a84631a4a3da40498103069e032c100453b89c63a1a1eec3ff063d0a1606283eb006e13cc225846f061a0d22062c3eb006e13cc1ee840b018a11a42a7828488c71b140018dd8818b0fac1ee846302da005401b84f30902102c01a816500960c7c17e86190626397c6a18d4b1ed214ec53b80c511fa27640ca8a728a7712042d940cb8196020a142c5410a8e0c7c1428ee900da3a4a231c03709e6108e237854f1dc50f8e2aa8e1687bb00541f58037009613cc2c8844b08de11a40b2803509020d2417e861908160c1c0b68d230a3e36ac0c981a300ca01a47b48d250846118c53b80c5812608046df89d90cde17ec301863b11fa090c0da859907c603d40628bf9182e020c19b83dd04a625d21f1c243047e14ec1f18a628b672fe47a78dbf0cf217fc12785779bae23a2231cbf91eb910c612889628693112c2798b87098a054c7be4015806e13cc00a83ff01710c0e0f78e1a81730c2418f401580420fac2798037089a11bc234801508c60e6c76683490816135c0d4831f0c320c0c218838f072e337429f87551a46147c2938ecd0096075405c806e89af1134010830b12221992231c4f317de0fac00f8037089a11a4010846f0aee102c26b81a9002a0c7c17e83030506118c53b8a3b11fa29cc53884e317b9118e205831f0c322fbc025843108c6211c1e88b751a46147c09d806f03aa2fe43aa446397de16cc08e8d8d0266118c5ce8f5c89af149c0ef85ad00d22dbc5ba8d8d09ad211e09d806f17f2371c3aa8d230a3e0752218c423086204c42d9c099024915de279803708160c2c18f446387a203aa1f5c3eb0a9e05c477143eb89e600dc79d41018eaa15dc0ea806f083604041f540fd9a4a3da407e415f9e9e3d9a01bc4f3108e06b40af80370b7a14cc199cddf03bd03f60498200806f211c0d6804b006e057c7a4846302da0abc18a89110c8216cc0b28bef0666077c032806d053e3da401182cd0126183c6ec8ecd069602d407e80829bb337645be8a429bb3376433785fb036e138c520838d849e27c2199c847035a012c01b815f1e92118c0b682af062a244432085b302ca0a245f7852d09fe0a7c199860f071a3d5c5fc8f529323264412989f49ea709447a8c24f12b50e361c68dd98486091c4e845b38736012c01b8847035a057c7a4816d08c60594144831507a224445fc864100023d4c0ef806508160a7c7b480231b720d2c26b85530206156c7b88f670afe3764337862b0b663d4444245b38b6609527b8cf4f048e15fc33785fb036e09442718969849e25a27a9c15f0a5a13fc18a82891eba3d9c6ecc55d0afe0014337840d0c563db46ec8f4d1ea3004c51c84a910ed3d26279846b1ef6112c03280670a2a3a4a1c6c38d1487290c12789f4871b2fbc2aa855d000a15fc206866f0bf618ac62d888500260e342e2835b09c60cdc7a08aa6871b16640db415f97de13cc0af8527062a0e34691415f89e60c540af84050b7a3dc4297415f855e057c7a88a771eae3d227a8c15f1ea21ce4233803700963dd27a8c3150c82119c24080371e920e6c766809917f208147b085510a8a07c40f9840d071e09d471d4f4989020c543208467051202645fc820504aa15446fcc40d1e823762430c2751ed1057e18a815e8477218411d42559ec209526eccf491ea5244627981a91efa2e1a485ca53049e2802423c03705122fbc02584f300b237e40ef840b062a0abc14f806500da0b341c68f7717123da47bd81651a4a024c1008bf9108e183c465890b107e2444424c17b09263762423c39b09ae040c7a888471196094447a4847909212a44234f519ea2250a7bbcbef1bf20c541c684f30a4e348a344c5750d1137e618a8df8908f12444234df99eee13cc02c85330b7a16a42d0852d006e0a245f7804b0d8a3dec0b684631efa0abc14f8d2506663da46fc8bf91efe0f4430788cb04a623827bfcf6d069602d42a983970ab60e6c7bf8f81122221264a8849510913e062bf88850cde18ac0098f5d11f53dfe7a88f4f120d3df6262850b03453dee235854f089a113c1028f798126008a6fccdf9066a04d408184229eef119c02c803700961b147bac29f1ee73b8c7b4c1f103e6008a0fac1f51ed13dc628f80010b593dae7b580e90172363260bc08d016a0d2c60b80829ea33d247a888f69ed702d4074415f9ed601640d4815f1edf119c7714e578aaa395a7b6c3471e813dae2798591170e147c6914f6983ee008a430c25104a621826fcc3351bf203b2002c55d0009)))) (q (q (ReplayFast.packedGroup 6 0xfd45314ea385460ca274ec04f00a21902695c4fb056a34aa749c44f02d62dd2741c82b07ea2c7a73ac4df16cd397e1d884110869393e2728b689c9717cc0914e3f828e0f42715c44107c11b8e37185289c372fbc075426f805209ba2b6c56d1dd914ae0c381cb0a552f8e1118be282b7056c0ff4e1782ce39a21f2c28307ca0c4a287cb5b0a1e0fa20d8c243036138560f881fe9c2713ec2354367880e0abc1b346698cd2008a371c3350dc535f62ba8d7c806f00dc13b80009c1b3a3c1d18ea69bfb158c2fc4cef89f211c24eec9dd04a625ea65ac40706dd32c62ac83f70b8923164628cb108e632d2462c47708ea33ba45ec8bb1bfa22fc4628483118522ee7068e13117a122c45d4e13890a125c4604e0d8926127c2528b489bfb37f45a8848f169537f6244849b16ad37e66fe81a298a331441ec8c4c9bc715e425e490989ce13944844dd9826a041a6e3c7b70f1e05ec414432b865609f408740d181a236d60f7821f007208023a5c4ed0e95074e1868b5a830f074c0c34da38142081a1d9c5b9076535d62b88ef29acf3da46b380229adf10042de8bea9acf023c1004be184462f82632c339073e3192699c1ef0ead344605083c506d502960528d829a1f02945d84d0b8b2213bc6824cdd8a0a342a63dca171897094c4da4c3783de0852614c17904291a562ee8694982f0d2c1ca4bc9843e360a443c3f50ed309142e2473d843e19ea22dc4430bb6177c39e845a84d3077413447638b2635ba3afc03d01fd1d5e1108b8a8deb0e7c37a8b7c88f311e423a8cd885b30dd403942bd86ee38f2139c273057909be13782d906ae0a423a5c44b098d14961fd85248e5f083c65446cd849e1b3238ac0430082312a363c2a9032d1ace0f484d886e3141463d40078d66001c3b48e3f0d8e0dc4003876900063bdc39746dd9c1a15ea363c71504a21b72003c88706e21b1c3b180030e5e001c256875f0882157c79f85bf03ba1d2c27f857d0cea1774132847d043e393a39ec73d17911d2e3638cb306e11cf60b2819303811b1e3b180030e5e0dc400384ad0ebe11042af8f3f0d8e13a474e40078ec6157c79f8e150c8a1d8c79f8371000e1d2c3af82330d8e1cf420681bf09fe1d5c443ce750e291d5e27b85bf03ba14aa3a5c0030e5e221c1b8473d80061cbc02280410ead001e001872f06e2001c443875e800f1d2c001872f0ec615e460b873d0546001a60bc0030e5e011401f82f48e7b18ac001872f0512022c2cc8e5105461cf2443c045007e344237ac66f0c5639421b8c37100ce0194289466189ca198434a437186e2010c02086f504a6312c36e4767894a139c75b43718ece01940f28763007e141461b400786e2001c3b442798aca09e21d9c57107650ffe1ff8886909b01644264bdd880635d2266c4e109992f262708ef09037206c7514b9d89fa34ca5c6c4e11c252dd627c8b8c96cb13bc614434987f20d22423c3ff108d06ae27d81aa94830fec5e443238ae6343a190c3230b560c8251dc02f02a924462ab8e2a8e67155c2e243b38766161a395c0bf03e60802371c1cd1bd51b166f18528864f012c02883268d1302f410c466983ea1a2229dc44d054211a2293ca3f0a0e29020b0c54f0a82085a00aced31379004600a801102e214ec1598d2f02e213cc0e3840b0cd207640e281610a4e2d7c69141ab889e05ac235416182c206aa096c12d1b1919a62798591089619a229dc4f3038a071c23781d9089e112c0d544d78aea3b5a07ec1c5038e07640d5409582ea03f2008c0110736102c27984d7014a0da42a48b89012a000c39744d780220e6c205838f002a13cc36284d70a751b162de8b890b22164c799843489af00441c784d71ead14ee7ab8bf904a226f226bc24f020106c60ca81b088c73cc41cf83a3146d0d262088bde819734bc075401189e600442de838f002a34dc69e829f1d06368c691401180220e3c065809589e6102c05286830692095400a809502550d261b6854d0691025615a8f6302da03f40728094869309541b6846f068a349212ac2a106860db2008c40b002a13cc194825500221ce41c7840b002a13cc231832509e60d242d98a3a88c70acc14f840b002a13cc233832500a23dca142c8f3049e241a12ac0110e72102c00a84f30652102c00a84d70a760acc14484f308960e3c00a82fd00a20c347b48f6f08d63494049812901ea09541278a1e84ab294c6b38a6c802300542058463002209541c78285069214ee27983248a3f2744129896e869313cc7528a3a850b1c140018f4684ab005420584f3050a0954233832684ab0a142408011071e13cc77185510a9e07bc2378255051237e2142c40b002a13cc142846706510a1617e838f090216043378655002213cc771854f03e207cc0f7846f18c603fc39986c50a761b8a07fc051050900462258463081600542798b7d0cde18ac28f846b0692014439583070022024c29681290a1603fc037472b889611a4144846b00a209dc186872b1a49147e5be866f0c56102c27985910b5a112c00a851f098e2e1c027832918c60bbc186828908ce1cac7b9488584a2093c463472b8e4e000c009872a88c7102c1c7801509e6118c2d98911064a13cc4428a3b9476113414f84689477014418988871a4a2dfa488c06503bd221e04981030251221627985270b5a368c14f8328908f) (q (ReplayFast.packedGroup 6 0x1bb62d4812a8c430c8427e8d5707fa0ca22ecc5d9183a188455f42e38582144c19784c482bb05740c1400d9a5e003417146e5889611ba370c40106d91b2651e824f13d90c0613883008d7f086c6ce43e5865a0f9235bc2e70d450e6671383988d63093c4fe46af8d2e25e4354c25313b51a5e128824f12c90eb64ee8251075918de44288c904a6237a307cf5d0a2b25dc284c25313b10e2e0fa8b9a8707102c18f42e3801e0b320c5cc431846062c60f40d3827e10da018c5b701a6163c11685b70b2213ac2d683f10a52034c2c385710ae600c427f838307f23d141718a3713a21f6451c80f71b650e0e2db859109d616b4069858707fa3502171c24f12b609444e842dd848e09243cc40d38d2e0ff4069403187161a8c2db838305c60b7401843ad849e259a018c5b709d614a41c182e3006214542848ddf07160eb46f58c1a871716dc1c182e317e216dc1c182e30062039c16e82d719a900c63078d2f00620b7416b82db19d90e0e1c183310716161a171c2e30c6e314a1d6c00900363a741d682b68c6f0b8c31b86a319d518de16f8cf101ce3362171c63705c61a8e0188d2e85c70b8c07386a285c70b8c1708ce88d470b846694697879a0eec20e46378a2a13ac2db85290a12377c05f8deb1825145627580070b22100c5db40d389d62eb205fc5150dfa02fc28a824f0e3902fe28a86b10be61b2435885f301a6048c5fc822508aa18dc027804d017e1adc34b8e290d5102fe28a80bf09521abc35186fc8d5f034c74e810f0e691a8e0ca86b10be6048c5fc82250c6e013c0268c8701ee1a8a28ac0bf0926034c248810f0d5d0ede12786f081a70edc05f80d3093e145435646bd880a050c78f43b781a602fc24f83b681a71be406985158012006428a46b1817e37cc35e84930eed18de31b84c10d621b9235cc0990d051ad60b286a784422e3a28ac6b50a2a1ae231bc6370d621b9439086bf049e1a9a358c703017d18de28a86370d621bb231bc0bf0dc20ff464181470b82069c31b472180a2012c27c831a8e071c8438146b18e421ac405f472d80a2013c31f47258e7e0e7c3a6472187fa381c64147038e061d64358c10f0e5a12a43584703817e127c35846a3817e1a5c24986a28e030ce41cf835c8dd713e437546ed8012006435c86b48d7716f468046b78d763a7435b46eb880e0abc19346e5817e1b863ae84a50d611b4620083bd17311b2e1de86d68d7f02fc38c84970e411a9e05f86f9092e1c0228ac0bf0be6381428a86b7094a1dc228ace21017d0386025804f01c106261d780a11cc9043e028804b054a0c8205fc0bf03121daa05fc0bf00c2006c00b80090032120471d810f08eb08bc6ba4189817e018400d848103120ecc08744738b260fe42d641cf8e4a093c381418980c21de424086bf039e062424485bd0ee613cc362441f89ca137c3b98e9d0ef90eb6030805d09820efc1d6841e876f093c35441c3867a0f7a0c4ce9d0dc21dca05fc06100be013c00c80bf1d3a06240c183b70d4e1df43bc87031c0a1b2c0ca851503850ede0c480bf039e12042b9823d0b52363a11ec4f91c39070e0e1847508e6326a0e1ccbd08ee32720c4c1890386381405f41cf8e6e1dfa0e1c05f087e077a0c4c0bf0da2070c02f8019039e062438e86ed047a11dc1db41cf817e1b44372805f017e3a740308515003206240e787648dcb0944372423d809e0134616823d180d073e23b81ce8da31bac368824f0e6216e437b473189021cc2368c1c30dda070c12986d08e63002446246eb83861bac39241c38096013c09184fb03851bae375824d0e0503b66508477199502fe05f87310eda03b2462cd2f079e08bc2c7476d801234bc1e7822f0ed91dd61fc83ee8edb014402584810b1e169c2d483248e6302fc24087310ae6002469783cf0be91cc63b986bf0dc312243bc46b982ee1cf21dbc04f009a308411e8c02817f02fc1db876d0ef21a9c3bb849b0d711a9e2b9848117c10ede05f8481076e122424186bf1caa15cc5f08721049e1c021dbc7730df23954069c24f0e3102fe05f81cf08ee1a9c1db80d30ee90ede028804f076d1a9e372805f00c2144c72582510e39073e02f801903120184027804d1842300c35385131c9608f40e746a780be00640c48051184e013c3538c2b08e61dd41dbc4ef0841034e069805f00320624030804f097e14541db86a708ee1b9412986fc8d4f30842648c2a876f017c00c818900a22ffc61388c5041e1b92076c7730dd61afc24d877f1c96094439240bf8e6231340768c510dc21224243805f00ba005c00c81830d5e30941db8229017e1a9c1078bfc8dc303b402f80190d6e060c612817b04461b82628cc510912120c35e4c518ee2123c35b4c4d8ee6122435f40ed809a301c0278c2d00a231345b8806100be01742408d530b12169c2d485b90b6e144c07683ed18aa108462884c90eb5354e030805f00321b642b9851503121d9662a847518491cc624087790e6208bc6a987648e631ae43b684a1079e1cc2798c06100be14525bfc4f916fd3bde28187669de715140ff4ef189f211a25e0c4f717810df620382af06fa2dd2776c49d0ac23a9a774c7cd07ee27ea6ecc01f069a2d6c6ec83e89d4f3a9c5c64ee1893a38324fcc4970b323c823e3c9f907ea0fcc3e349f98f960fdc4fc4ed794160fd43e64ed38fc2) (ReplayFast.packedGroup 6 0xaa41e185870b4e16a45eb440988120dba12ec5410a860f0c5c041b1878a1d320cdc923073e245a06ecb8d01a72f0c266402d805a34ba057c3b501a501360268d088157080c69740a987a201ee7668ce080ef17dc0d8407184a61e4a006c02f1a5e066c0068c7500e23d1c06e80d51e8a054412e8755041232441bd80af0bc2324c7bf8c8e80e303747a380db0eaa31d4054819b001a05440c18eef0ef201b4034805f0412097406a8f45005e01c403d8437084e0f9c64080770bc218746498c91057a323a03dc425192901c606d80a902c20354104803f050e008c038807b0eea02ac21285e10c3a331466643d79b92370c2828b3c83373d1c06d875518ea02a40a881830ef23d140b0808f00d2026408381fb0eae0374178832b00da03543ba819b02b20f5c296825d1f02330c28d8dc89f033d1c06d815104ba33027bfc61d1b2d3326412840f1031037606e8f46998b331415e8cc89efb155c2ac8aea9eef09241ed4f75877a3dce200836e9ee3340c1b6466989ae19a27b7c04b00a20c82296c151033637fc2964f678186382a7b1c33d148d31d63aa8e0b01aa030c06d8c749ec308840f782169ebb164c2a98f5b869e0d340114f4f89fa34da7a4c39f11411dd621d8775084d3c9653e8f2515153d1e70587549e8b1d54705808f005e00fc0a8818300be0a5c0114f21895e3c82795c43d026210d2686c44b1a012e5e7958b96833334345a3414f829e06626e4cdc316852fb62aa8dc892270d3c041400d85d20032339c04f17d90f761d083a312250d1e1a38392825f01a4097867307b93cfe6d382069097212c03f806307fa2e3c7b44f1d852e02e22d5c5ab0b4e3c7279ec40304b505ce27d84ad02e606ac374425b864a096c18f41638342058a79dc3c50eb93cde1e28bce9e671d2415284ba9e5f155c27287689b3704d46cd4f2789ca3892301c6030cdd3c8615286628fef157c249857c8f131fdc249878882e705cc2344f1189c23172777c5751ddd3bd63e183f513ad05ce5bb817308e13bbe3bc83948717017c1c543db87b6093c12987ac867f0cfc5f346038c5639ba11fc603047d3b56767824f1dd10e461a383909d9f29241fb87e09d972b6c2708ade9d2b29342838a4e9acb3594539439187220fa25efc4111c750e461a38bdf12be0e423fac5450729043624b84a313da09143fa407f80fe043273bc091013e008a6ecc4e70a3914462b285109a83120c6a04b8f861237620d8c4e30361047e1de811e845308a45c74c0389fa1d8a0f0c4f3180506ee0dd81e09af706f46bd4e3d880e3c4233fc4f50cfd365e1b98e3c96db0fec5b6466389da198a099c1331b2d39962708f36947700fc51d4a938ab22a4a07ec4f701f9192e270864a81730ff405c41a78806069a32bc4e10cad313e1fe8ece893b127473b4155807205521bcc3e71a850c7618e82db06f10c7618e8c4e9cb3100c726c4f91c930a9418f4e3b8b7a3a5265ec5bb19790ebe05083ae97330f145cc4449894215bc15d844102f611fa149c44108920a4a714c4ab1ca9388627984ad0a6508d62db82348cc314143308dda8c5b15643164dcd851a38846a84d73878235ca2d8c3f501ee16c26ddcdbb0af9358e2028d6289870cec26183df010a373262ec55518b915b6220856c9c4f092c273853c9c4b092429e4e219c9211626f9c5bd080610e26f5c441090e11ea3b8c5bf0ee136de26f8f2096af36d45ab850716b136d6281850516a936ce27084e9120536761108d67013a360a288c4450a21363e2ab8559152135d622580111aa70a940cb4d418882376c34a8c349a0313141ea81d10a251b8e371853299e30d046db83a908221a1c13b8391018210da676c48f1ddd33ae2558ce989e611aa669c2230cf5332e12788e0997b08b4650c1ff0a8a162a062c1ef01893276466825311c5326e04c80f28dcb13b43724c8783d6199a62ac1651b79314e0b2867a98a33bd433d4c4d849e238a267c507099d30b61148c2b8776382231fc2d30c7d1b7619c85610db9309e1a0830d0a1e0db2612c44b0e3a13e43728b65021300d40844c21854a33ba60fcc1f0f2e09043ca4c1f848e090c3e14c1b8496092447e4c13849609144794967865a259a430c04510c1301e19483fd06260c82601c4ad08d51d960ca876497ff105421b4bfd8b7a08ac0a38e588bd32ddc0b88736822b09142f48114977f05c41b2c5ab06ca2efc1024be1869e0d3469249738b7a2e4a0e6cdf512e507260e681c91b5519662628315038917662ec865917c212742488b4897c319645f08b5097e313bc7264be188aa196479341a98042068c0d481d105dd2f1e229871c976f00740058176975b126c27385050ef608ca5cdc24516cd2e4e2c88bc6971f0f3c2b9858c8c9f16fc27b81dd0a65142e285864e957f3da41024a3d9c4a11b251cc5a9065127766da873c840707bc110809d04052746110867a81f707bc07d496784ee0c4a462c24904821f2a442c3f70fe11e66028832d1bd51de62a18551042d1dde0cd84c68ee30774132476d867e0d9a1d7c3af17250d9615082b506ca1432049c1f301262e923b2c4df1d951d761518cb48e9b0aa41b5854d032d1cde27d846e8e6b13fc3a5473185122e82390c24712211c761868664814f05bc05382048e0720bc1fb8ae28dfb3b5457146f98ab23cba378c4fd1eb5))) (q (q (ReplayFast.packedGroup 6 0x27b44f9871b09ca164c4f5810d0a3d1c9e28187148e1b05043ba412984562e12089c143082210da086c5c11c5e0ecc4f8407f9322176403f81290e4e044c129851f025201fc4c3810c822727b44f984e518b90436393870d0ac6094c4f68e4f13e501fe094807f0e36043412287fa80ff04a428f807f1756091471987f280ff04a44428253025222142b1857b0cde18ac28f89e50f8a27a47378085022608ac100807f097a322a442c95b048a1eba094c5d9025226420d7c4ff032636aa094c1af0a3e04a41158c8e8e1b263c4c58909156504a66c78c910ac615ec094825313ca27cc38689e8825319bc31d862b15222a941f9833b1cde004c1f18085051204a44424c919b1e263c4c589091bed323e1cd814101323d640ce80f2835f264428f8dbf0cde323c0d7898704a62eae7198100930f38cc00a41af930e094c31d862b0b3a166c4f289f313d22eac19d8e6f05120214205812911c206bc4f8859109de2d844f54129881604a24c3c63b0c5616742cd898312b6261c5d58243067639bc2058289119602140944c8f93da2a36129898a8e4f1c9c54687ec956713941f1490993060fcc4c34885910a242455947ef8fde1fb2546c3f707ea2a3228fcf530a3d04ce2028143135e04945f7813301d50f862ab83e09903059c6d84c7f844231d263ec49315611ad605086b48d4f02843534c758142360a5fbc7af07ea261a4fac36d0a260d141a1816f02d2008a262cda3040205bc0b485511c7a2dfa0a4c3c1029107e60fc84c48e371c6c4fa47ef8ffa0e7c3f74bf58ac22fb2001c0031ee119ce001867297d7000c7ae4be180063d6a334c0030cd11616001858482ab000c0aa4bd7800639da0b9c00302e50e2e001838a9787000c6ce46e380061b8a31fc0030c7d2efe0018bbe957f000c55f4ba780062f822f4c0030bd11e66001879886cb000c1b2450b8006142a35fc0030d7d1d7e001875e96ef000c5bb4b7f8006359a5b9c0031ef503fe00180fe812b000c04a40c5800603125a5c0031ed11436001850c83eb000c0fa4ab580062dfa374c0030dd1248e0018e18921f000c6b0490d800634fa30ac0030c2922fe0018d2480df000c03740238006008a448c0031a05222e3988b8c85bb0b743ec824b11e9221627484e5121d1fd61fb87f28ef3065467c408181020fb23bac0991ad11d365c989f08e7313f46824735820227d2094c059109a04a417e8eb28e5f096c02d800f1a851ca627484e112191c9e1f988848e47102c685407780ee39a238dc9ed092e27ca38bc4fd00b2071238ac5cf09ca1472388c1950c111c361f98df680ef01dc326470982ca334a369c49f090a222a169c00305a50ece1fe8624860b064c39a429d89de1d8a096c0a1176103f627a8d36809b0a746c340438006028c7bc4007800601641d981d9081635a4094804d0de20c1c18280fd003a04b2001c043000608b4003404189063372003c0030082001a355c17109f61b021e2c5c11a0d048627c8236807f15443fa4003807e1ce40038003007e010c0a387270d560482001c03f0086000c1e287150da50f1602182530789144e28982048e0b16fc711403f807e001a377c2450b611b3627a8b7a807f00fc355c22b00851a6e1228cb0807f0f2c01f4657832a195a020c3cd007f010c020803f028e03c231ec4891ccd17461fc89728aff0fec5d3452f8b5214ba1bdc48b06f5144e2a8836c899713c42d644c3896a0bda1bdc55f0985010e1bd82210085130e26f85011b75111e2b18bec8767016427e81c6808b0fdc02243b187e6130a1bdce450087010c12886cc86e31cbc63c4121824202140018041007e03c404c839b076a1a6c39483f717ea1744380429387ee1bd2021c63d0086398a033c40117d5019627084ca80c7111c1494045873e3942021c0070dde1c14021870d07620eca021c7050796018c377851700ce0194022804100861c6c282851319e60dec63e404380c61bbc02187230aba15fc336868d0ee9010e28b870500ce0194022804300820f2438d8513076614143868cf318fa32dc1bd84770e9a33da031c6ef0a2e019c032804500820e6c1d9870d00c61c8c355871b0a260dcc1ba837080c71bbc1cd83b30e1a1c14022803f073e1c240318481092e0bdc154871680c71bbc1cd83b30e1a0e7c38480630ace15f4336868d0ef2103c3888bf70c851de637787759bb61c6a031c6ef07360ecc386806700c6103421386ab0e460e7c38487578142190a355c6ef07360ecc38685170e0a019c032871b0a261d5c24786aa8eaf141402280410e9a33d41bb8c7e8e9b12bc3ab43b38e0a36b4206874d0e460ecc24084af0e361d5e33087168e9b38dc38d471f8882120c22c46ef8e3e18f60038b730bc9178612182450f5116162f0863d1ae207cc2a8858501422e7c115840706da00f401182550d091b3e36786ef1696128455d46ef892a122455a46cf912222fc24388c28bc318f46b881f30aa216140508b9f02de178231ec0a10456360c21f461d9ae21544050863c898b00f434243d587aa13140e88df8878b35c42a880a1004e02845cf803d0456360c3678d710a8a07cc2a585510b0a18740118003078918760508d710aa238f21e2c0231476010437783c501dd17de463824b0f55178671e80228b0b07c46b8452d89f20abc20385848a370a9477843c3895e) (ReplayFast.packedGroup 6 0xfdc4164db995d20e7c5874d8b8926271a6b8c0f300f203c2683c2a9112d21ae11587708a1f143c04b80bf10d6340e0b9817114f2023c102486b8a1e340c43548e19a0e2382631ce8915b5313e6c58b1c94f3153c0f881f312131ba40cb450f94f2143c2798097017e120420582a51aa6318c724854f16ee02360468db9189e0bec17880cf1212355a627c3b901ce313a53cc50f071e21aa287c48114f2143a5fecbfd1ae21f8a6e4c32b1d611e8e6e487a3048a23b26e4c24b04861f423c0cd2f0f0e091c3c04dad9b461e8c12387e49b47092412589008d8324ec2718b368a1f1b0404b84810a1e301e6038c21198700d402d46c1812e02fc240850f09e608ac360817502da368c661450f9e0a143a6d5cda70641367612189d8814707fc10380a3169534fe0218b4b0401348e69182470482231a691c9590486232260fc7ad07ee25c25b3cd23132d2aae55588d509c22362555c4e309d227024c6cdb31d3229ea446c5bf04c9221604e8b4a907f3c0448c84e315cd1fd64428ada8f130ef45e741559a7e225204bc53b0af236740aa848114f2025a1f5c98d09c6232a04bc155183e127404b8aab0abe124c3fa883f0f1222341f5824b16cd307e0aa8c1f0af236720aac0bf090212740b881ab1c26225c2a7844d174a00ec0478022812f101c27a8481055e14b444b809702a9307e60f848114f1368e00f8b7e911b22342498ab69b3b004424e4d8f9502138c48043af88020eba6c3c345117d35c612588fe80fb10140b688bf0086050c095812517de01f40754d679ace090412388f09acf241412189e09ac3236c121896a9a8710347aa4d3f87ee1e3a697c24b049220f2692c22b16fd348e1fb87b6820b2f840828b5a9a23094c4364d0b848a090c3c04d0987420e8c5624d078482091c4754d038902193a487c5bf04ca099c09e890e99e7036406f826699bb13ec0b8847082c301e40b04cb7922e0fcc4974b53853e3bc234ecb530d39230646084a509262a0a603c4f31aa60a942268c0698a30abc77846f585121bd2627c2f506560e0c02d832096cf138c5b34b5389be139c4a64ab982da05d44488d109183230444049f1889a3142460c48b10f922ee46084a5111f124c59f4203840614ec45d82a5040614ec45d8481111e3082460c8b7091622ca447c48111763bc42268cb68d3b2d4c271894e8a7714ec2bc869d111e124c55c453b8952128c24888c088733d2444a426184c210e21b6cbd706d90556240853b017e11a42a685470a820552101c203117612042de84f313e2100c627832f12e61b12627c0010bc9080e45d8203189d1dde0ac8776998702fc2408cdc840713cc05f84810442080c0ba816d1986396c14d8b7e84070884240846b0406330a66ec6e916ee11a2666c2a91d79331606f80db05f5089611280b70425330e05f816101662dda65bc0bf1915325652b839f1491324e73e8802980f0c8460385b31d4932462c283d0991f01e41024c7d980e3a5c1904c4f844202fc45d8c4f053e0acc0fa8d330af213cc63e83d11922323c05988be991f13cc05f81f51922323c04788be992302fc240846b156a15040598216991f06740774c8b82da2f0a627c8bb090213cc23485410a9e02fc6278b77016637ba627c8bb090205d46774425989e109263ec0bf090214ec157852d08d231462278bd6983f12a424888b297fb091c12487a094f316f44f884f51baa3cf2470c8ff0486276a45dc8bb10d721ac470849314f2093c510486b890a127c435824f10f92a3660f8a8d048a092c46f4bab8042003c0bb450f8a1e22c245dc8bb172708942df877116f92e167558b1a96fb087c39e8bc91113099c06886d38182084a287c4931669127624e86d3093a31f444443fb86820fec28747c984921f22559c2a700ae0c82552cac31cc12a8e12388e8953b31441004a9b818e085a548c407068622445eb82b106dd0fbe212813507dd1a8e35180ea951f2a741cf8a90951b092460f4a2b87e6282a4f9ce3b0dc61d324f8c5bd09ea14a20aac15506d927a61218a2a892f125c4f48f2493db028479d49e9893e125c437c24f10dd029610f80a493230a5c18f498f810a382a4c3c5c1028e069a489c3f707e62072484c1031225238643d8869849e21a2442c3f7104d218e0f78e0b044218540ff47af92de1ebc4c18735849232c2208c99100ff147c2c2807e867f0ea419f407f90c601fc28f841104a61cd2427c59307f22d8239ac39b109e1cd2208c86304a610423fac7f5151d104603f82690a3e218c2088b7d0cde27b44f283f70f8a23845fe89ea8f8b092c488441184a61f121a3c411068d218e03f851f04d2262c2c289890f5e260c1fb855d12b616fc4318b9b09c213a44c688cb0806164473848638736213e0a3874d8b7a100c21e42698e9a094c03f851f0e9a158c4f681410b7e09a447088631e1227c42058b9288b7138422d474d8e9a26223fdc24312211d3628f807f0ff6158c1298145080a16fc4f6826911c2218c784874c8ff7147c0a2840500fe16fc4c5855d04d2232c4278f09172626323f9caa3081e2a6a328c5930ca11c6e2c985e48767170c691407f80fe161428f43918b8238d203fc07f132104361a484110d0e0e444af827d072d01fe2ec810d00fe147c54683b304a6263a1d9c4e504a6164c4c485c11c5e0ecc4c6410d80fe)) (q (ReplayFast.packedGroup 6 0x29c5d28255056a2d2a032c0970ac6024467e81b10af619bc3228065146e29647478a4480cb014c0d88ecf012e158c04880651aca1362032c56319fa29bc76780648363158c0488053012e02842d58cfd0362122a2d5ced30afe0a246e58a6e8917025c26c84e10d5d06c6050848b0b36110c6e58e85051205942038512812306c40298563012e15f433a85dd012232542d586430d47297c74488748c873b3c2b1857d0cea1774337862b02e632243158ecf02e6183443c8ced1b5905ce702817102e62e942a781f30e1505ce042808f0e0205ca2d5c509095a301a284ce051a0502460d880530ac6025c79b8e9701223b4c71a823f951a2fb20d8c0530ac6025c2aa857d0cde27b476781b11aca17120d8c6db13da29bc7678c950ac601962be866f0cda1554032873a81ff1f643ee87db041a1f92065c7870fd233b43f24091895a0aa40d88d070d8e027c66280910eaa2ddc6568a7102f61ab2029c509080a050c2b180970af2014c11f80cb0132383c09280eb002235a471a8bed07e603fc29bc0110206102625d826887bf0a7c5a5426996a622fc55a41b3802205c425d8b6a81d702642028143024a396421d83e7026a3682065c0cb0ac615e404c826908c600442bd80eb0cde38d447b85fb16ea06ca134c873028602642028f1f1d02294477b88f6847f158c04b823f06a209a4231857b0cde191403f8e8f0d5d09a62848053047e02642028143024a03d42b180971e3e0f2c2be866f0c8a35a421d85ab131a103437c826914b20e7c5b94269971a39a4773828907ce0c7a11fc0530a1210140a18563012e026409280f51b2609a407583b108c615ec4e98b750cde07ac11f43b182860f04351840884d3050c6b4811f15f104ae47b8f1310e503ae0a18d6880a7142420281430ac6025c2bc859d1c1e15f4337862b0c76195413480cb07be14dc2318011013204ac0928d9317de03ac02983b114be23e477b8874876310140928579002219bc31d862b0b3a394414480930c863a8420783b08c8713e408180b9117d03fe47d88771dee29aa049c4bb19dd014e2028093174a014c2f485510a9607c414480ff1ca60d6c2168f411e4514de20281431e3e0f2c04c81251d020a9472c82fd1ace10ec78d8c0b07ce299a1efcf4b019710140a1809b07822e6409284091b260ad406542698ac6025c2be866f0c761914284859d02860f7c32180991a86118c1348d690a6e23826a1c509080a050c04b85630afa190c336868d1e3e10ec2068d43073e3b0c52f4d43881a158c04b857d0cde19b42ce855516e6019412989d496e73b2453e4643812e14242ce85630afa19bc322863b07be1954525864308c62dcc72246438ac615f433a85dd080a050c78f899a87bf10140a18d7301360f043218337024a102407a8289171a29946a183de9b3b367447e4ea193ae090c47d4e819c0a05c40498ba50a9e1c2e0f886e90e6d05ce3858173133729444398ced149909a62bc826887a71ec41248c5d133636fc336868d0cde19547438e9f05fa0f4c3438e8095f3158c47b8a4b1e1221ca408c81107ea2be274cc4ad18413a5e0b882a9014d3a266768a5a85cb164c1fc82e49a37138c68d4e4f96ce16f47274e7d9b6e1efa428c8510e6a1e0a73bc1710d9d39d65a581fe9cdb3bdc3cb41c7838a39b40e3451182f6144223fc44502f60aec23f4e63895a0042730c79702ce1e1a727cc03111d38d627184df1209358e47b8a51149a1d944e94ce38582338a644cbed1cea138c4824b7593a6065447b4b7389c22dca106c3390ac608325b5ce0509f611ac2a78b6a96e73bfc2218ea709a3059414484d0870338d441d420d888a395c15d847f041a0e025b5cb6b16e51eae12482410f5527c612482470f251b3e5ba86eb13e20df2053cc890bd21cdc2a780a680ff15e403f449d893a1b3a5dfc4df177d2ad65a98ab49a0f12b4683471f8b82358a36ac5910da9105e272871e815f105c057425d895e09725c7c3fd171d2d4e2268b529c9315547be4e3d868638f2706c4071d45198624d8660984f0ff46134cd587423bb25dfc4931c5d1c5e7028bbe8bd338142f44095812a028a268c71709a22132619ccd505ae33623d2c7a50496090c3e947c9848a1e4a3d2c8ef048a1e9236dc6db0f921aca29bc59d1c1a14dc6194e459c8a23dc12189d29c8b091c12088e298371eb412588c88fc3306c3f04e3591f2092c3ee406588860192711c959048a1eb270cc7e1048a2762359c6db13a9019619c86b300c937e66df87270ce927ce70389f29a171abc274863689b32da42238cfa85330a6460a43538aaa110c6e5835309b12e060b28efe95831ffc1fa8ac091770fd45f6488f911e0fdc1f987b4911f26541fa87b090bb1ee41fa89ac8fc71f8c1fa8a6490b33a8456f483b948a32c43ee46cb919a32c43c942ab9ec6291214cc2ab05322f5c44886ca8fab342c3c2824b10751f3e3ea87cf049623aa3eac243048a1e82245c48b0f9e09244ed45b18a1e1f5412187a68a1f091412588f08917090412287e2812f080c2d8848b094a21642878097117516c628785b1012e143c42e4097812e143c12888c0812f261c04b45b1911e22da1b5c2a906d62e042268bd6867b0cf420785b090af215c128887a9bef0f2c6e74def8f620e7c3d94d8b95ba0fdc414485d8406362c42e4dd595c2) (ReplayFast.packedGroup 6 0x6240508f3b19f50e661f88581073219bc0508645136a1b7c5c6828913e90e662c0866f0caa19142cc8b67136a110c74284d117190d8e0f68e0502e2390c0ff809d07bd005600380970732005469189b70abe2fb427188d2802b009c2bc81ed010a023c04e85e905120a9400a85810cde18ac1b1899687330e6400380971e2226d220ac69712f10e6600389770482258a1a4c55f136d0cce75f8bec86271eac71142b193e2306a147cadf07ee20aa013c6eb0142009a145c3f707b5069e027804b1c61037e04b8c5c800f0944003825313bd02be04c81ec811b102c04c808d0d060e02029c04f00960712003c25100a6062400380af01be38d45468563012e2fb47a583f7034d037e04b856300a6062400380af029a3b3c5468332815f037c029840b01320a2c1da8143024a044c0998bff1cb20c4c057801f1b190a2e003857901be102c04c8683070202340b28563012e15f433785fb051623f44ec877914e90a2e00385790816026434180df0702023404b856310f215f433a85dd1ace33b41d6408d82ea102c04c868309f2004415284ad14f209a40468e4c81bf001c029818901be2a344c68563012e15f45f6866d0d523d2c1fb835303d61f0a0a6c403076a13d435140df800e014c205809901be050c0928113015e36a46c68bb71dc5037e0038a6f10f23c4c31b400780a6062404b8579000e0534702817103da027404782690bd20a7c5a581ff054a035c06f828b0e9a12ea145c5630af23b3c7ab857b0cde18ac1458f4a83db05c427e820503da153c700428b810a027404784d906c507b60b88e05040a2afc2a78b9c81ff0fdc07f414d80a61ab42bc809707321abc2b1857d0cea19bc32a8645031213f41588403035a155422186b31dc2372c734807f05120a3c145831f015e0bf41a48667190e07b40a6434982ca015c02584fd06761af41a48f1d1c722afa1ccc3b509fa1d342de8e0717be38ec2f28d17082a1b8c29f8001006e355c1cc80c905e612e235ec72714d50ac62b1857d056219d2356c09700a6001c04b86a90ac615f433781891d9e15542708e190b89001e20580990d06001c0b88380800f143404c80070ac6143453a84df14de15f433786550c8a1ab2321c7311b95001e2b1800702e2190a35dc3ab19e20cfa359cdcb05123d3a158c2b114951ab62218dcb09a239a2351cbdf1c761cbc4e246438afa19bc53786451115029e1da80a682270ed408945ab8d7a0042245c171076a02642458b6b1d0212ea289cd9d04822a8a075c143013226bc0928d9301d6386a1aac4e106a914360a1877489170b9404c86bd026511fe12988ea876306f4190438189f23b8c1acc54f03e607c4237829f0566008a199cbed09c618da196cadb07e62c6a0a6c14d16c50ad620080a102863cb41d8425584aa144c15a850c80a7094402942dd96360fd4413420d93ca0e844fb41738af21ffc1d087ee81972b2c1d08a96814f050c3a6409189f20f2c1528e591a6e0cac6d282f280cb342454740538ac6014c0328091014e083404b857d0cde032c71a817305ba2a3465842dd94a223dc77b887282e71fa4736878681ff0fcc3ef40cb8196158c2be80ff0cea177419686a281ff158c2be866d0c6219d42ee80fe8197158c2be86750bba19bc31580cb02e638d44cd8cb10c1a34bc6768da282e7266c1fb81730d450aae0b88e051c8607fc14d82ad169508361e0840101422e420d8c6eb1d262a441b340a785560194048823f00a6029a0d3c2530f85029e2b18463012e15ec33a85dd0cde069c05381b111f2138c1c041b18ac6025c2bd866d0c6219d42ee81b107ee0ccc5b482dd041a36b2199c09709c616aa053c56308c615ec337862b05ca029c1968a4514b60fdc1ae8e57010a07a45d2432d82e219d42ee866f0c56158c0d883f7008a1c04144808508fe1cda11fc509047d0aae04884f300ca0f0405086d70a921aea11fc4f30b7a12b41998c18834f1e1c28887e481230244357412b880616f41e581a7063e38ec07cc32d01f1024622184e10122014c2b180970afa372c68e866f055604ac1c0848b06b208fa245c62b0e020fdc730443b86560bca155c563012e15f433a8dcb012201942bc82ab087601fc77082b088770a2433f80fd0bca0b2c5f78b7105ae1042155c5630886025c2708d1d02ca15f4337809100ca014c2aa82ab040a07a433380a705ca122c21d42ab8ac6025c270857d0cde024402982ab08771acc41d42ab8ac6019404880970afa19bc22184e11a3a059415585550916321c33381e903fe035c21d840d1e1a2782245c0970afa19d419c82b18e4e2942155c3cb0886155417280a70cce07a40ff80d70e99029e79182aa8123019402983c1014210041b4836f0eae158c14483430142025c6e587190fc60ac45488091131a2ff45f6409182d22afa032c09119fa014c2b180970af619d433685dd0c6201940538ecf0916295c3f08bed09c623dc2d5c8f5041a363a245c5630122025c67e857b0cea17742458a5b0a2221d226cc2890bd1122e03284fb02e2014c2b18091012e33f42bd866f014e3b3c33686310cea177431580ff03620a4c3808289010a11bc23fc54f174906c651a8a4d08fe21ca053c0a10916029c04b81b109b1122e76982af0afd029e05384e30d86009e15786cf1c7a361c01341b1951a029e38b8e0502e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f240f780d1018e0862090cd9104c90226044822b005a0674044407b828e036403d40938456024a044c089099a06e429c809716f2048411584c88ad704bc1314539811214de2bc84ba89b3051c1e88ecd09a308ac67044cd9c6608ac0dc80891bc6132604b857900f506e60448579071106960dc81a4805b00b4103409383fe07c4103867b013a024c1b1829f02462dfa097c0f1025e192213bc75f04ee05b415b40d381a639a201dc03b007a081a245cc57185e132462f42e198860b8461c441596ae0b0425d841519ed11ee2a78286882b129c24688c28803173431440899c6602221efc5030ef50ebe1fb83f310490d4e115836285ab07a462a4089845602245578b4709be1c0c766882f15c62c2419c85030c962cec1b189431172092c2538cb10ea502261158089197a0b040ce8dc3188908c6583840f164102262dd822b0582370c6798265040e369c637406386a6018c1ef408799b632bc23b8ce680c7018c0438e33168608c4257808909ca2cda044c39b197a059411884af167a010459b406380c61004699847a80c710040318b16810f261c5a240638b0a100457a83390ab220d41fb822b05aa105415583af12aa092c24580850112021c1008d8303d227342b78bb91a3e018c5aa448b8b0a2bd41fb862c882b10041158b4f0916105441a448b810a360c23dca3104a6273220ac58515ea0ce451883f7048a18b2200c3cf1c6608ac2dd8d8119421d54654822b0b76162c2a282011b02099c0608c79041e26e21efc35307be0f742c28d6d1c660fae5568adf073a2c121efc38107bb38cc5a243d3811e09a21d7c36312a50e2671983d087030e041e3861c870316ec11583811a7231a42a28cf304010e061158381197a067461f4381879a2ab41c083cd051e12046b6822b06fa081c0b28b43160a2b7c59b84e5051a3b946a843818b760e046798bc887030f3441583cd0b7608ac1be8201040e05d42328755087e22d459e89b9143605ec3b1884b190a03dc58f437d8b7633ca085c0f702150d562ac85af0bb60a3422c853917710d4e544835307360b046e98a73045e2a042dc83230b1625f42a2887f02f632bc3aa81fe86a729cc11783cd1ba6338a1a3c575076a02ec1a3434995ae0fd4405400386fa1bac157840709f20ca401a80031d26016a199c4030b7a38ec33f8f2b1b410ad622285071d3e0dcc23d423f847e292a145c40106de2f9c2de8d6f172e3cac1c4423f873e29620d9c78d07e61e2a08fc7db07ea291a089c6450caa2e3470884cc821b244c56883f51009039656283f71025035e26086a107ea1d62046c83301ee2ca203ec82907ea2c72022c78f07ea229200acb8f03e9001e00a800712d225f200ac007002a047c02283b501ca0fc4089807d021a223a03ec11301ae005402283b5011a15e4707838100fa12ec5a9411381ca001c00a8045023e025c0898c1f0b320a2c1e94113802a035c2ae8007012e3cd4206857d0cda1a3474f8ec3138d039600380d7011a025c072811303660ac415a41b38af204ce70281ed011e1022089c015011a13e4072800701ae025c152855d1a6e044c1588332822707b402b808f0bd1039600a8045076a02640898133008a00542bc808d0916050c04c8113080a049400380d71d7e0ed408f8097054a39642ae82fd17da15f41a9866f0c76195478d83551d8d035e2bc8015011a01142d5814d008a005404683b50e9a07b406b8362808b08fc0468015023e001c022809703660ebc048834901c90ebe2cc81ed011e02742ae85e90afa0a9433787af01ca0fdc1d18e7c81cb26740728db6847f06cc02283f1011a005400380970af2050c04c80eb024a383c1cd83cb047e0fcc29b8db7136108fe04b804507e2023400a80eb073606cc08f80071b6e26720d9c045023e023400a80070af208fc0088c1f051616744c980e50ac239aa072c9930742260a022c1b3023e023400a8007012e011415880e5056b3afc62e40e5812e001c00a808d023e06cc022823f075e0ad427183eb0f26233c1ee82930ac20ce42bd82890cda03f433f863111ae369416582bb0ad60c7461d840d01ca37ca15ac2b107be0ad44c243df85622a4a1d7c993119a1ec44ae89830ac2138c1d08b9a808b0ebc0f6855d011e0274189857d0bd22fb4337828909be18ac3df899d008a269a1d7c5bd080607b41b180d71d1906ce0468015000e025c2bc840501d60e6c1e5801103663afc69183e286ab091c46843539dfa25c21a4c3f71bde39f215ac3a307c5047e013808d800e0054046811f056a0d244cc83f70f710d260038015011a047c15a8c1f0b32167404b855d0afa19bc1a486cb1e1221421a4c57d0cea1674727834907ee0d544fc87be86931c9c4ce42b58d5e023400a8007023e025c22180990b3215742be8d1d0cda059410281e906a606264b8824f12b9047e1f883c10eae0ebc050836f0512047c42e8f3b17ee33544d083f50f65047e1d7811f05690236003808d082a025c788408d802a001c189850d1a4500560c4801507e2001c04b8579004e2d9c04c81ed0d060e04046816513760f7c2fe8671069215f21efc97711a61c444b143998f6e0fd44d54189802a1674003809707320f7c4da8e65000e062404b88cd12ba21540b3807687bf025c0038015073226d44698d1b10a90e661cc818916ce26d42ae86428313) (q (ReplayFast.packedGroup 6 0x94c6fa89d484ab09f41618d00840f0f6c1fb81da823f0ebc56c83f5101903fe07f811e83b73d34127825112b907561e383690b52162a0e8c891053106ee2c8862483032d2c0d4818083730eb424386ae8347155c6a3418b86220fea0c0c54f01b22d2a09ecb8f07fa320c011412f9bca1332094c1a304ed0486369826281b30c2c332403b858a0bda00cc4e709d22d42004c33d00322fe4004401980321c340044035814605a40b78d3e803300241158019006a00ec00884ab01b100ee00c8d6d024600241158035012a007c204403580123b6401d8123001208ac00c814101323d6409e80e904d61bb41c285a9006a04945a58f6b06123db201dc03b071e002201dc00900763b6206cc57118d100ee01d81fb03f215140e8822b096e31a420a403b83aa002600c8d6d001234cc00c4009845600242df803b04c901ee2f08c130fad00ee004807b04560774091861901b2081c1008da70075036600481dd09ea16fc03d85850066036401c8619064204bc09440d980120774019807b0c32048c11581ff007700ec1904009845630c403d85850456002406c82070402369c01d8619064103662c2807b0012186406c8da70072048419040098012012c02881230642381430f412184ea187c16681711d89036625d8619045600640ff81810a9e07cc0f8803b04d202745bf85d905920c840dd86651a4e122c090407b845601ec2df82650b0a062c03d85bf09ea08ac00c81db01b2369c13381b90f321b8c190820f88ce12e206cc019040e07fc2a8854501b2099a03dc585031612ec115820f040207cc134807a841f16140c584bb07a601ee25d822b00f5062e004801b0246392c70284bd056e10520c0c1ff031607c40c041d19d8a2eac16640d981b203041ca41b9837208042a885451b8906e606080d9072d00ee01d8860830f2e940b8854f1c2504a613a862f059a14a4762412786ca095200cc019013208ac093819d040d049e00c8127030e00640948c90830f006409ec22b0282326a00cc585003103ce17f81870e9503be6ff82648113369c6d7407b9cba1042031c41d03a1006619e808900c608ac07780190e7a01ec066864f085215aa00cc08901de083c047809d0456018c27581b9027a1dc4079850b00323a740bb41b986060222079c421009e09a42e940ef8456018c04480ef0e7a36f45cf81f303e202747258b7f01e604f428582ee81e716fc2758c1104d6148420d842081df03cc11585bf060604f471f80ef0072023c132822b09d607742908421009e054c2e9892316fe0c3c5c340f3845613ac0798dbd173e32f42a781f101b206e460885210836131a079c22b0b7e13ac181813d05c603642c585410db203ca171c4eb179235dc725854f01e7142c2638de509a902a62e98420811303cc031822b05c602243a485d90daa02a2044c0f301120b8e0798b9f06fa32f213bc2e3098d03ce11580f283a31fcc66f40f386e20e240798e3f00c604f40778039011e0e44355816d0cc609dc3208b8703a2068a1c8c0f306e20e242ec84d881e708ac26483710712018c6b880f307223b3429c85d909a103ce2648d7106e2018c07985399d3a09a2079cde501e600e46b8853902ee114c277842305c6108229ccde5007213c40b481d7099b108469382e308a2352a264c3710712018c214c6d507a11086263842100a20b4a20acbf308210e261168e471a710dc625d8371045a16ec132437180c637941c4865b0e9612da0dcc22d0b7609aa066c22d1de631a2031c22b005a0334115806303721cf40ff854508520dc403dc22b03fe083c2a78ce90a8a10a424e807a86e3152c60883710ad506e603180cd0372083e11585bf04021514214820e8373033411580630b7e023c0dc813d028e0364060868f1d9a09946ff82131c9609a424e8c5a87d702fc134849c837308ac3358062819b08ac016822b019a06e47198ecd187d06e611581b903fe152c03180cd06e317941e840ef9b0603ba0dcc22b0372223403141b9819a08ac03185bf0372083e6c18e3304ce0f4409e80ee8373018c11585bf1b8206e46ff80cd0456083c0a380d91d9a084c1b88988841f018c0ee8039025e369c066822b01e203f41e841b980c6077401c812f03720b2c6d541b980c6077401c812f04561bea097c4670701033611580630b7e03341038cf319790336031822b0b7e033413241219a22216a066ce33019a018c255822b03ba04846bb868503f2003c16786fb1559048603181dd1c660334255803902ee0e0401082cf155a16fc679831c819b018c11585bf019a09941cd8d6b0a8a35dc01c822b0b7e36040908165095612040ee812f1b4e05dc1c080c100420b3c18e84c918ce083c63040cd82ca018c255822b0b7e03346c08d6b024215146bb803910d615ac0bb8381018200841678481063a0dc426440cd80c612ac1f5822b082a1a1400782cf006a35dc0fc8583037216fc090816509022f1406686fb0992319c1078bfa8993232c4c5807712b5105603185bf19e50fae115877100c7018c19ec22b005b06740164093953e2c5c57a839d1579018e71980628113024c25e4063899202241f58063067a105404b8c5a882b2d6420a8abc8993018c25d40ef8e5603ba031c08904ae15e4031438982e212da19ec33d07110e0678782b6867b0e6c04483808433091419e41b98456) (ReplayFast.packedGroup 6 0x2a341718bec837315e40388007175e06e421282931ab906e60388007175e11543ab81b8887b01c400385910bca01c43074425979e0ef4212441b92d62584272855d117501c603880970daa3c121f2cdbd110a2e7a1e1c4030546019c1de8c151eea10f41f28d9506410b5627e81dd08b5042e201897280e31614038810b10d636fc33a8727001236fc33784e10aae261c6ea84c90b89042e16a807110d6042c6df86750bba094c517886d09aa28a2085ce33137101c616a84550216251c03883c31c6638bc4a043c380e20b5419d4071801201c422a82d50216251c6df866f0aba092c3e28cb107ea0f0c78481fb113622b43c488b6878736fc337845505aa042c4a38071049632c43e280091c663a0c79b8ade867723bc12988d883f715740fd407185aa01c20fdc50303f501c62ae83c300e20cec12987bc867715741298f090f05042e16a8dbf0cde155c22a826108fa042c19d841b0ed2094c555433b9b7e19d42ee833b10ce1e9426885110f45042e16a847d04c2002427a8dbf0cde19142ae8557046e1604122810b110e1da4658835b0bd20dc4145c2a3051517a6784837f15aa0a24145410b89c213a408589348b0336fc33a85dd06761e9412587d509a21444476447d84c20b546df866f0aba0f0c719841b0ff601c220dc25307310f0e3e987951e121e1219dcdbf0cde157419d83f51222317427088ee8677239c5088f0906b50b5619d83c3048a0b546df86750bba1b544338a1d0836135450c43c38daa1edc12987cc85ab1b5419d8dbf0cea177416a8cb309fe11f4122886708360f0c50c447d8aba16042208dc708f90b5619d859109de16fc32986d51b7e17a412588d30bee0b5448b45f79b7e1b54130833b0bd2092c2f5c24511cd17a633786450f3e1e3c119882886771b54004833b0bd20e641298ed68bd310942e6cb6704a63ba2212c30d09de0d041d582a316da074c09a842486770cec36a85cc8bc3317427289ba8b9b317427289bb0b83094c50e458396420fd441644c1925e0fd43cf447f9b7e19bc4888c5d09ca236a19dc6d50b2236fc33786cd07e2244419d81dd09810cee6df866f04c21644366840711a6191419d884108fe246a19dc58305ab0cec6df86750be219bc2ae8557127a2114220817b0cce0b540c6458384a6239a2c0c7bb04a61f42145c3bd051515be1018c5c8adb274400345638c06160226ac5050785106e3db824512c50f0e244856c80bb002c02e434389da1352159c5bd056509862c9841a81b3114406c404d8686013212ec25d078507ee2718dba83f31704130404189ca0102082c1fb03f1017602e8104898b028426244d580da343222dccb309fe116a1cbc39717d90a2e520828a88ff08cc64e447388fe23521a9cbf301ce30ca159c3f91cbd0836106839f159d09de05e821683e739cc5564193977e1e8a0bfc17f04ed02060c9874a80d70c345f883fd1a020cd4035808082c7062470281630a9e1cdc14f82b282c707cc23981ff06a606240ff81630dc911ce74c800886a708840034163853e088422582051c0a03cc0b184d883e706241a989d1000e112c2bc84d4831306245fc80991eb208ac2b58205000e152c0f9435b90a6094c432418993a2062219bc5bd08e5081e6588786831313e40c48009054a08ac7204189800e1b9415282890d9e158c2b78189040e0e8c7a8896e840f36fc0c4866d0d1a19bc3158013000e081c1ad8337172a01222b7c6cf000e1b9414482a50ac6076c2b783a30a3d15be0ed8dbf0cda1a34337862b0026001c103825304a20d6c4eb8337172915ae74e8123000d158e2408749012d14e625688968a6b068432c40e180be0794070452f9d3a22fc3724521893620da26ac4f909aa11aa0a7c5eb029d01be183806e89b3023c04e802289ab34ec25d4385870a2fb2268c5f704861f22266c17b141d132650e82451059068e0b381a2898308ac0584499830a1d5470a448b9e661b92178c32b05e111ee73d8ade88bb05b421441b383660fd41fb88928877007c2144439887222e2214cb77121110861b28ed317d902a65db80a888370ff4366437d8902198c04b435589320d52120c2410fd609144f142c385860df220acb4f09c231220f9c1f304090f565f0830916b6047470f41f389de102c2a885450a9e07cc0c083d500aa0c347af44118902068a08ac3f50229102677c853c856713e42a78b4b056611ba1fdcacd15e20aec54c43d38aae1172120c24904821f5a1e3c50b098d06a616981a90045062e2608bb103162f5a1d7cc2904f1032e065839f07462a821cbc53503450e565a484e712890d261a483f707e6208a1b8c37107ee0fd448a439188760c7a1c7c38f09ca13a4478438f91d6139c51243858abe158c4db437d9672139c49d43718f360fcc3ce436996420fcc570436586ca139c2748a7c86cb241427288fe867b2af42838aba8623155c715430f8a5e0c7a181c4f51c190bde12787c685270a241ed81db039a0a4c0af42e387b60fd4024825104a63bd200cc01912ae13944a54299881606ea123c24705310b266f38528837306e428f42c389d213944a042b787e60fdc40741b98d5e0eb40dc81db1a16081c0e684411b99091e121824713c50a664798241120d09ae57a850715e109a66cf8dd084cf154423d426589061c52131c451035306a406c41cd839a))) (q (q (ReplayFast.packedGroup 6 0xda46dd8cf909fe02041eb41bb8116002414786fd054a11f401a83f10376357c42c81971dee0da2147c5bb095e188a126c2e3011500d601a808b0e1a23a4132825311a506a60d48153178d00d6126803504ca057a126c24d051e099403f428f811602bc5378265051d0d3e5f08f6500450a3e12889b4806b00d4126c8fd04ca234c12688e884cb2fe4045410382060d3c0e94035851e09942e6808b07e2320c01a80af137621544da808b07e2320c01a849b0c3e0f7c4dc403580b20ffc2c9857319a607bc11181690d7e00d4184884c87bf022c2cc844307be1cc422c45cd84a6109612889d8851f1094127843c84cb16dc1478264887b28ac4fd428f81160fc45e0854b1a5109960458651196d022e04585cc82ab22fc0b1408b9036164c1f8808b09ea2dec76a408b887a1c0c04587f50ca60552045cd8b1baa166421e87030406157c2be86751036022c13282891aba0a3a329cdd51036362c5df828f089601aa21ec1550ca61fd421e8dd48cb32e3c431443d9036164c1f88659087a1ce476a4659975a362a329c3f11036164c27c8d051da916262b982230b12197c6c045a58a8e16940b88e128b4b169427d86590ca6119c0de83288ca7152c2a3853f0a92154c345865316bd19662a384fb02e207146cc8653862a000224bc4af001106960778a85049e28b2077ca2d01de094c4e440ef81de1b545a040ef9792087c39e81a501de2d5a0d2c73d043e2f240d28b55145a194c4a8819519760b04077c5bf01de125a329c77102e20b0425a88bd19cd06965e4821f0e7a05640d281208b47159c2818eb48aa711bc2d185528c5b2ddc7784571981208c21ddc3bb0ae10756050862d03a9193e1178c748c8705c40b1433d871a0cf4293c0090d910cf619e82c109fe18bc2b3849d088218c429381bf1a3a103c39484e1154e0b9455645278012290a19ec4b9093a0cf41108ce6871b002451f824f13dd0cf63178567093a0cf42be866f0c8a0e345588641156d0e3600485270a0e0e32317c6430c5d192e04b8c468c93137c04b8e2e8c87093c4f346419cd218c60b289d08c5f002451b462d8aa235da2d3c5a7147118a62ae8ea88c4b0c4c00343d9987a31041ec8c04872f080c1cb440989ca102230fc30d0de1187619c842c80d713bc03541af8c3a26f20d1c4e70496068c0d78d188c3b1b540af43438c820d0c6f042658a0209920d1c24b09a9042615286e50896354c27c8d010c82068c084832085970b2c794831e8c1b059c42f4603877a1d722b8c5710b1905fe0ac817f0eed108e2db84b683cb108c0f245f781421b4206bc0bf0e9e1d043b980d718c917a620f877e81af1a841fb80d70e8117866c1803902da060c062435d95b6303c73f835c88b7102c366438b9106093c438433182e219ea13bc45b1b0507de1e18331182902f6156829b017a1ba20fac057038d060e226857503ea09dc01140bd817a07dc1c58182878713ec227816b08dd0cc62a68d2b11210a1e5f78320811b023451241f78aea07da033c403077a019c1e18f2b050e109a195c3a90ed909fe198832b059e09fc1f445c39cb213e41528dc91a6d17062c884ed1e7114b6296844f18a114b65a98bd70a59160627f83d70a43112c5f8450d89ce123c282859e845312bc11444d589ce167a269c1510eed134671a890309ce2a1a265c3cb172d132614b8320897b0b045ab8cd0892f3704109447f8a421e421c8cda5072111f644a83f31149116e2b985b70b16031c7b044539afe111e1e78008887b245c1fb879e860f16dc258858883ef07dc344428789de0c1c12d405589de0c3402a8e1e84ab13bc12a830b050d0d5628384d2829713941aa413f8282052a078c0b7027e03c209acb8317e21c740e981350ce510b62ab8d2c884b3b4452443c789d60f1a210c4fd01b20c2c0de8d3c88370a5c1d8c0d906160ec2178c2f1026d104e0de863e876b1644265438398ca1d421c0c5030225037614480dc80ff01fc189800709de16440388b890626183a1a9c40b00aa34d203fc07100fe143420d407f80e20c4c003841b00fe050c60684370296104c2058455013206040928ee3026a2edc6c6407f88360f2c60e84550af212f403f8313000e0f0460683b500e2050c2778353029606041c08ee2833f067c3a2435387060b2c1a9441389de0c342098d010a9a0b4c08181d288370c4c00384ef0b2201c42bc83b287b70c2c011431380e20b8e22a81b8853b0c2c14b84511db50a4e5148243129906e604c822b02823d640a58d690d09068e27783070705062e27481a280e315e422a8071087a125c0dc8071000e16442bc843d0316170c69883f1053a0a4c7bb844709ca1702149c18b037201c42bc843d0b86001c2c88d3107e20a4c14ec43d00e20c4c2f0418b83160944149c071087a15742be86750bba08ec1d6825309aa27820c5c071087a06e40c5855d0afa19bc1498071062610f41ed824f08350a4e2ab897512fe25643d684e5110d062e00385911a2a15e42778baf00d615342298b83085a35740c58292837315e4038843d0aba15f433a85dd000e06e42e181bb07e20b8c22d8071000e15e421e81b90b8606ec1f882e3053a157422a825108410b8e21e8071056211fa0dcc42504a201c454681b9087a0b8c23f4425837201c421e855d08aa0d94212445b8c1a1e0426a8dac884b) (ReplayFast.packedGroup 6 0x8b4066c499005502f624b80cc8163137c2cf407780ee2b6c571808300fd01de57180770c86245a041c083017a2922041c08313f6091440181ef1db1020e5718203006a31740418ae10e7e02c400b8eca816301dc48b81dd0b7e1644738821f0161020e03b891715c6020c272864315b5020e10180da80ef00d403b8ae109ce020c4fd8243019e020c043c0bd08a62922041c1030106225403b8ae1091e2b72041c07715c2139c01a80830a7a02f45248009132e021c2aa855715c62b6c07984af015a2eea041c895017a29244cb807715c219c46fe8ae3045a02b424c8082810f021c5718035020601dc57084e701bd021e05e8a490206021c72a8481044e2b7c03b8ae1006a140c1608bd509a9021e4cb8adf00ee2b8405e8a49006a140c116889515ba0b040568499091e2ef426a4077817a292401a889501de2b6c274816700ee2b8c1898103072d01de05e8a49045a0024183857300ee021c4cb40ef817a29242df84f301de12ac7148997015a14ac04140ef817a292439f80ef002f002439e821f13ba005c22e4103848627ea077c89515c6265c05e8a4915ba124c3fb86750bba144456f800901db112c6a940e3860a346206dc03518b9033e2b78ae28193025c5fa40bd849e27ea05aca4904a2265a051cadd15c21394282848301463adc57140a38146059439e822d132e1264056802a8147010456e4087815a020c1288a48810708b401540778b6e12c427a852a80e713a433785fb036d011e75c893f09ce2d0a017cc2100522dbc2f0804b017e31b2014c02f00e600a4027804b008e13ec0e24047817e012c7018c6a805300bc0148047055a0a6c06d8abe808f00bc01480db147900a601780290d3211b2014c475005e058c02381a5005201cc3a482e7058201da023c02f008e020c0ad80bd0309020e236844f03060612039c02f0a72078417382ad05d6153c33b8073191e2dda039c02f0a720bac0f082e70cee012c05f80cf18d900be0068475010600bc14d8073117d00be23a802f001a020e0b880fb087e15ac0e7402f80e600bc3164073854a01ca040c22b002d01de23c808680e701cc0178017803e005c00e8b7e80e70ee411080b5069601dc1c98073058e198c00f808109e6065c362854f0b5207f404183791c9902060b8866305820d2c00b801d08ea07f41b58081034a2d5c11581e7097a333c6638c7306ae022e57b848f11390206115800680ef150477840738cc60d2c006847501b602d46be8c170cee151472d8ba5058208ac0f38007034a2d5c07684bc8057308c014c0730d6e03bc65480730056329c03b8c71194600a413882df06ae0a4430886130c02172418084bf01020ba46568097074d0206015828680e702046528c8d18ee308c039837701c632a2039cc2318ee00ac6538ca500e609cc64680e305b632a2039c07718e2186c6a6807280eb0fbc20e402b991a022c6338c23005632ac654807718e20c5465182df06ae028c1d2837500e9028e03b8c710c6a175c16c80748057308c6338315194632a403b8c710056329413786110c2e0af403ac10318ed00ae633802b00ae016403b8c7119520c54651835700520b7c65a83190192321403a80a31932044431987ed0baa0ba42e58cad08ae0a52088cc8d02620bb403b8c71191a32646548ca306ae32d465684710d1e115c57589fd012e03dc6ae8ad08147319c01580591b4e327a015c07718e232a4633831519460d5c01482df0192321403a802b00b6044431985d50b960a5422a868500ee319c18a8ca318e2032464280750056016c0888ca90c6600a416f83570baa172c148826d00a2028a015c02b1845032663380c919560f9c08d8d9a8193319c064811b82363232064c1a918ce308c0158ca9081a01dc6388315062e328c65a8357100610dc21a85b91c760324406880b0f1631dc2528189195a0bb465241a998ce044403b8f3f193d062616c8d4f1b2d040e0648c8c81df038c646408b81c6308a040cc8d0192308a03bcc8d01aa308a018c4f309563a2c01885b7066a1b1201ac07704a601dc01a842480ef09944b1824f04ca00d44bb4055861a0d0a01ac08b00ee0624040823d0376080c1f88077190603bc0458035035a0934081805503521cf211ec0ef047a094c433423d81de21540778077006a06b40408579040608f4126c03510ce22dc459855f0afa19bc32a8765116908f61868343091506ee040831318f503be07781b9011506262c9845a81df01dc2c983f10e0a03bc50e83f1011601dc2c9870501de160411e84f9010200d40d68b3f0926094c4dd81bf081a211c0c4821f1b0627740b683d5117d03be03b83f10b261c142c080810ece00d2040c1bb010203bc10f8253137903be03b808104c22d1c0dd80ef07e2320c45c8035035a022c2478505175a376459d865d012a195413187651689020604583f100ee164c04041bb80ee164c04583f1143e020668284f9037101de01a81ad07e211f4040873d00ee06ec37e831303120cb20ddc22d1a0a152c0ff4077806a13bc27a84f910b20da4196843d02ce01da040c47d006a059404084ef09ea13e442c8369065a10f403bc49b00ed020623e808b07e2020424081bb0dfa129424f809706d235d419641bb8b7608b45ec8c68810305940048035011616642ce824d065a0a3c37e8dbf0aba19bc2fd81bb0b7e)) (q (ReplayFast.packedGroup 6 0x1f401b812d012500de03e805907e20e6c04d855d013e0a24520839b1b9e00da04dc07d00b2026c03281f90062032a03ec0590eae01f4072839f03e601640df8ae5006207e457741bf80b2025c2838445037e09964c38006837f15840c881bf0cea0dcc74841f380b21664573803115e63b7457640e580fa0e7c02c83f1073601c40528dcf149e093c4ff40a5832219bc32280970c8101f602c85990b3a0e6c04b8bcf00fa0394038855d032219bc32a80a51cca027c0fc8289159619fc17e8e87158d029640a83f7159101f61cd8059179e00c403e8599012e15746dd82690a060fdc40a407d902e0fdc565405980fa016401a809b873604b203ec0350736343c03e8eeb006901f602c803507e20e6c0f9809b06de1574144809f006a0abc554405980b2025c0df8e830a0e01f202cc09700b23a0c408855d0afa19d433685dd0d1a071403e4059814a00d41f88097015e016427e826d15520ca43148b04814b099400b803504da00d4129824f1346029452b426d87423bac3f94265806a0fc41cd8e8310220e843f981f9054608c427a83910605095e0b881fe849b12dc2cb423d8aae189a11ac17119a501d618680751705089e2a18bb4841b17840ff41b7836e22da075cbf901d507f627c835883f312fc32441f7855207da0f0c72d078d077e1f9867c83ab1bac296405d9c0a15aa00ec01d00b907162b282b4825713d409540eb880a03aa0ddc17508b9053627a830e814f029c0a641b79c6621bc44041b1845e32820d6cbf900fd06461018dbe830b088c13b411d8e02021a088c4410d221a4c3228607082e0b5c61a40e38afa19bc33a85fb0b9e18241828dd880e70d042bf8b65184e04740e94067855e101c448836c80670a8c1d580670066169a00bc86700e627640c88a1f002e285c189849f0e7a36fc0b2866f0c8a355403989d90322287c00b8a1717260c4a00bc1850322287c1018dbf0ce219bc07188e90222155403989d90dee2fe42c287cd010e00d400b8e270a1e32c20c2ca190322287c433896302c605b403989d902f606140cbc22b0055064603989d9143208b4433845312c6040624c80f281c7038c3218171143e12bc61040738862040450f82031b7e19e42ff8073142e190c2bb411181c6139c2718a1d01da286a039cbf90f9a09240808a1f040636fc337864513a205947348a1b0b2208840f786f700e623a46c18615010a028422884d7010e00d46328a02820304046698165142e038c1118573060e28740f783af1431040643380e3044615cc1838a1d04ae0aac25781e71432123c66040e390ce038c50f81b1020227ac50c84910abe15ec33a85f1032e0642071ca1913d606ec0d680e3095616dc27989eb046a280c16482bb0221038e50c8a1d03aa23a427381c5032e06c40438559006a06b40ef80090a2606dc26a80e31435077e1c481e7045e33020eac1ad045e0d8a0e2c9eb094e219a0cbc16513a2065a0ddc49510cd06de0d880870ab200d40d684ab143a140405841b1804e06b60cb8a17035a287c50c8bf90442219c4f584a11b7e19bc32286f7046623a47058863098a02145c780870202158c50541ad8012183c2b981a913d6285c0438035044600244ec8bf90f9a09240d68a03073a09dc0a58a1c835b088c6168423077506a611781d4832f002421889d8831b093c545418988860f4a0c1c4af08e9056e2818656826312ac7314111845e3362085c41908d500ee4868061084d00de231824f041900c601b8df300762f74018403b8b5600dc6f98403021613cc2de8111066e16b45ec85490a8e152c2d2855312ce00ea088c0371be6100c08584f30b7a0cdc2d689c50b4a369c0888532806f13cc2de813102b600dc25684030b5a00442d28110828b138c62e40378b7a13cc0c185291bbe14cc219842f026206240ef814503f2369c01b8f0683131694729418389e616f471d842b0dc614cc29480510002148a0adc4f30956060c234810b0b7a3a2c01b815b1e621b8c71d403780020cbc01b4183895616f42a385410b0e056e2198eba826304c467584ab0b7a15041af413182c6051c4e8815e82371134237411188ce330c783403b89ea096a014cc2102da00a4374803b117d040e2ab8d490b8e0f840b285e706c1019e1de8bcf00cd027e04b8dca8007000c15784f9080e0f0404f81b100b60ca2079c17b005503be40c82bb0ff901de2b985f4800b03cc088800509be13944e086d51369001603b84e509be16641018005161a263c632400589ba03bc0888591046e1394081811b000a1d3c09840058a320012098c40d170a2e0c1a688628237044410184e5020601dc2cc898f0db901de088857909be139426e8ae70b2208dc03b411181de137c27285170b3213740d386af0406382c4e88bf910c60214047809d02d204445738c6516190446042820301de13942cc842118c604f41ae40f389ca082407986ae820701944c38c6281e703bc26f84e50a2e16640048987116212946fe866f0c5600244c38c63045615e403b8b370ec22c047288c65051202145cf820102d205bc2a8854f04aa2dfa077c4e509ce145c4a380ef0daa24ea077c4e70a2e139447f824f071d036e2db8e08815b09dc2b98331015a12dc2c640ad9b0607bc2b98a9a810f01dc04380ac816b126c27287330bde30a40c640ad932e02b405a8077019f) (ReplayFast.packedGroup 6 0x7fc01d8573001e07bc0ba816d08c22fac191841d0fe632fa01dc1ef044207fc01d803d00ee088400781ef001234cc7a181f700a205bc0b88201067a023c07082d309e20794618405183ce330201dc00f1a6618bc01e80770442002463f805103ee338476680310b7a03c419e81e309d6174466c803b06e63392028c22103de0804047803d00ee0faa01ec03d0442062a01ec03d044207bc1008221018e084a01ec00f0aea15cc2a08bf9044200240068dff02b208446fd8069007a0f4402881e100620cf2028cf43198100f6050814901d100962838aac80370e34007c2210036003c05586fa804312e401884ba8037274400d8221004207bc01e8f6716de382c05086470ae612e424e8c428037008411081ef004a008405d8221001e07bc5b780610542086c2b98211005608044e880c7041e310c101801b034a3b340284061804208840f7820113a2322c0608467017e325a010c22104263d842b9800f03de07fc107800d1cb9006e101820d0349003e007801b01763ca200dc2750d3e3d82007c0610502003c0f7801b004209f4000866905a202ac6f386810ae6002411082e104e212e412b85b3029901861108060841b123424a849d006206da030c0ab16de0b84139828703de12e416782cd00c20832143c69f03de16dc6c082cf070e085a139c2e116de09cc25b82cf059a018413bc5e119a509ce25d82e084e315cc25d40598eaa0162113c2af044d09be1368e7502d22dfa136c16f1bd9078e1688de7059201b40f14269889210046a8425586160422113c5b9077e089c5f341a9835202845ed400b80160202052c0a51e05092648a812b15a108fe2478dd8847b0f3c020422d82f6082e11780cc83f708ac06641f797de31b20f9c4b50976119c17941eb966a22c40bd89b4824f1bac05082a91572049a0cec8370a0620d2055c19d0155072e27184ce838b16fc71041b18b720f340d841bf849e005a0cdc4470081066620e8c4f19c9062e7b080c71b0505ce1108cc082ab13e42c88d75076505162f9804e825701fc63f80a481e7080c03f4073851201ca052c0a501cb090c00b40a5814a01fa064c1ef0e7a087c0688d84814b080c01a80a389d23172028c47719ad013e027805100be0184716409b80a20f6a049c4410912062a032c415015e254a02cc2ff03960702020c22d0b76163c02084b1001101066ad8093197a059402c85bb00ca01042c78009095e35fc24c809a813f0a5c12a409b81e622c2049ccbd02ca01642dd80650082163c00484af1afe356c4da4065997a05940498d5b036e019402c85bb0b1e12046bf8b43137614446a28e6880cb32f403280938b76163c0048d5b095e2ce2032c58500b211042ab845502ca16ec2c586d900ca163c240855b0a8a35fc10081b71ab626ec051801702f60ce40f5842d09b60b0c27f82ef0c29019602c85bb1c1235fc4d3849901e606da02cce3300b216ec2c585430012362404340598b7638246bf8059134a094c50340598b76163c00484b100b238cc59f40598b76163c00484af00b238cc59a405989ca16ec2c78481197a05942c583390ab23824719805908be39a41448b3d1aba1c8c6278b1d10521bbc00b405986a200d42ac85db041616ba01bc4e109be2c3a001c059013638cc0328561073e00dc04b857d0cea19b42ee868d00062b9c0e28ae48007001c11080e500ca0e7c2b080970af215f4337800717f2026c00180930e86293c404872104922474064823d10c6137457983370255019604d80030af2027c0038bf900ca0294049875114ba20540c882490cde244411e8929162a218c172812b852e04aa052c065013e029400340e588861384629864a80cb027c0038bf9006e026c001809700ca08fc586874f102607e41248db918ba16f42718925180604ac065c29710c5027e719809a806f032c01b809b01ca0e7c2b083a1013e2a544048987149e2264124860b0bf104b62ff8258813f039401b809b013e032c26f8561073e00dc096817281cb032c01b80e503f22b22096c0090006025c231824917d9039604d83a3013e18ba065c037013600c4065809f8c86024201bc0370137016404d8579012e11ec3928ecd0872027c003862518c6190c0b181750336020477b81bb0331027e5fc89d10322324c0b2866f049619140cd8e690c86318a04dc003012e026c321805908f63c44631409b80b2000c04b847b028a066a02cc0a10b0a382c003400387360164001871f009b2fe40034037873603aa001c0590736025c01b8003009a026c1cf856100fa027c144809b0ac215f433783f106660d240fd838109fa0dc203ecad507ea2022026c003006e01641cd804d0ac20e8403e80e5013e0a240508f7281cb03943fc407d87420fd403e8aa701cb0284301407d80e2025c2b0857d0cde191435a8e68809b00dc03e8003088601c42cc86a702ca192a001c0370736000c04d80e5009a204a072c09b07ea013457d409b856e2b02001c003006e01641cd839f0742026c1fa80e5021a00c4569837b15ad03961fa804d0a4e0a2c0fc8b288137026c3f8881d0bee200204dc09b021a00c4403837b1015026e04b804d0a4e0a8c0958833081e3c2a026c04d0dd60d9c1a28154800700dc02c807d073e0e8404d83f51062000c404409b954e2c9c3ad8ad503ee024203ec81507ea2bf201bc39b0af2)))) (q (q (q (ReplayFast.packedGroup 6 0x94443b408980b6002401980bd011223ec5358a6d035200e42ac850d14cd0226007806784a237a202dc03301560114028c00f00123aba022c4ad09e63a646a982a516a6112c66185a718f900ce022805b001e00cc0b184ad021e2d4c645403380b60644337800f00a202f40338081011204ac4888033034e06ca044c8e7049e23ea040c20d1419019e02d81910cde18ac007804500a202f410f8bc90e7a277406885bf010a02242e981770606055c6998987044a00d412481e10ade1c040528afa80b701c40d7804502c605d402e805b0376020407d405b808a145c0bf404580a202f4022805b1d82037a02dc05b001e01c40eb405b808a014405e805b1426019c12989b080cf284c49b84ef0ade13a4594824f02c605b42258a6b09a604a410f8bc90392048202dc4ef00ce0114028855d017a2ecc27284e71262058c0ba82a500b634dc4974067808a014405e81b71086139c2b7835a808b014403381b7008a06cc019800f02f2065c429406787e201440d3819902c605d40b684f900ce05e415281a3064e160c0e8834880cf066427c816302da05d4028826303ae3a7403382a5006a077602d8d368333014416e810d165200cc0cc8178834f1664028855d00e20644007866f034e04ac7848033041e1f1a0ebc00f0012066409740fb81da001a028c1f700a2030c07d84e509c2077420181e30422093c0eb4211880625cc1278a6883c728444b98a1280a307dc05e856f00a231fc3e3405183ee02f42b783f101f606443378675001e080c0ee805112e613dc14581e302260b54283821080a307dc05e856f01f607740288c7f0691014610180511bf22cac36a8211849e299a107c1e30daa093c07f41e3817a20846588ad481f707dc0c8866f001e07743218579017a28340f1856f07e2043415183ab01f60ef425a82f083c7190c50681e303ed08361278a6483ef190c0fb41dd8c8607740fbc071035d07763218555032219bc0ee8a0d103a0b743b481e3849e030c53241dd837e003c1018643017a31fc01a8c5d09c2030c534871310c6274406c830b052e35ec19041d789ca030c53541a789820dc4019c0330c05068e28b8ec1018e3bdc76e8b2a833315740be800f0012128c0cb89ad12ea058c321816501c623420cbc00903b2190c0b18165089605f4251855504a21f7c47d81a3004e03fa0bfc009001e04bc018817e831721dc128885282ff26ac1288a62825f29ac12889b0819f09443da40bd918a065c122886513ae02f450a8453019e13344b040bd832e091405e8a0d118a275c0c5817f00e21cf40978a1109e201e20cbc8c5017a166c3ef881d032e2094038873d02ca36c440f41978f1a114c06787b502f6207a05ec8c50316190c0b88197048a1f7c05e8824832f275c05e8a14831705fc2f5879c82ff090c12587ca82c3210c0bd8196825f06443378645097e025c0b28e69141a190c47340fb8aaa20743b482dd05160432063c93512662efc42140bf8442137402981650186069c0c2805f1b0602146fd80bf0b32166c07d8c7f01ae39e43a183830ef9030e39e8171025e030c2f9876e81871cf40b8845302d2087c5e489dd03de003c005802302c2150413d8281042e030c06080c71822130a0b0c73d02d227740058023025e05c410f8b8f0ee2114c39e8165043e277426e81ef082a0b0445e84b50322339c5e9866f046e19a4322841d033233942b8818a825f137403cc1450e7a05a410f8bc913ba1dc40b0817f0426048403c81d7025d05860b082d283b308240e2c0710d5d06be4d68253141906ae24684a30349067e6318b3a831f0ee46be418b8a0e14145a641878a0a14720bec00f0012147a0bcc009001e001a0acc0210a51053e0ec819e829337641828cf881431294071403b801200ea03bc0770141006e0a484e70035052647884df11dd039e07381f6827b100c70e40f1835e2732074c3f50b890386240851b0a7502860d58171030e11ac22684d8807700ec05040ad806206fa055c0ab09560e22055c185014300c43074077895a12ac0318643001e057a031c00903ba0712030c14f02f900f601e8a5b049e281a01ec19b034a2c0c0308b0b06260644101866f0c8a1cf40b28e690079018658180311626069432188a3124e3bdc01ec6d5162100e6526803914a214140318a4b03b600f452982350072294447b8061149e358c32a865d047e21ca030c1db007a294c2b9803900c6292c276844b02fe018201ec1db032219d42e7803914a2080c01e8dd911ed00f601e8063807229440ed805114a6018c384827880c7076c2b9817900c3088c61b405189ca3b7201ec643149500e604380311496293401c8a53090a009427b85bd1e9625c40c8866f08060ed45278e95022500e65268873064608b44b8402590e600940078f4c804b00c40128a5311ee292c5268639031e25c2012ca4b11ee13a45268c8110e5006e2718a2e801f08840f781ff001e00e46c1400f80a200ec11c800f007a12ec25c8159004200440b8846508c2131c02d801b004a31ba028c0fb007600f40108d83001e0024028803d17f2018452181630a4e04ac66588f480c3003c01c803d0076023c05083d11d9a018c25c816d0279014601e803b066212e201ec0ad007a15cc0f78a9d042900f60078009007a0edc383403d80122f8c0f38bcd04ee00245f181e703de) (ReplayFast.packedGroup 6 0x218a009c07f1a66022414b82a700c2164404c85e513da01fc051801307fa0c340388c83069e0052051c72510c5004e04c807f05120644337862b0066004c2bc85910bca02244f6808281330224030807f00eb13f402789d10836218a036c4030616264200ac3fd0b2200545f081d3026a01d44af854100da057410e407183422f1a037c5bf16f9018603780610b7e0c4c22a8b7c80c301bc18981910cde19141018061013239a2030c0a300e201bc18981910cde1914101820908aa15e439e89dd043e059406885d3181200ac03084b51971028e038806f06262f24042820317f21e9c2c2891f07ee34cc632892a8133059439e4071825638cc037c1ad01be01bc03881910cde191410180a90132028c3cb87871c2e0dfc5d487e68147026407d8071032219e42ff8dd6813302a403881910cf217fc0518dd700e202a4051809907ee313204cc0a301120644338866f0132155405885c509c203fc12788e311e20acc07488e4814702240c8866f0af2155401c83f70146237c7978769120a36cc15980a501d31bd46ae40a38406026405140a980e2080c04c8455006603cc1fa80a901d2263462e40e987ea064433780990aaa1c8407484e101ff093c47740f380e20644337809901e60bdc48880fb849e1e52079c0ff12221e5a054c591006601c404c845501e6179405440f380660fd403881910cde19c439080b10b22093c2f288f081bf04ac00b824f11f9036e69980da81530d94054803881b73c5401940a987e615ba04cc07f17f22a32037c9ed01110126699804900de051c0e2406f809201c463d40498af204ec0a1814117f2012400385910132102c277829d07661ae428583531696081405486f1029e01ba067c39d02f9031e5138a7f04562cec51383c514fd02d61048101034902c62ab8f26815b05a46de40ab863a0bcc0be40a594c202b40448875014a23e40558a5902c605d40b6870f14ba001c77b8c8b0876297a056c08910ea029447c80ab14b2112c0558a591aa600f476f8a5e815703cc0558c58814b15743218a5901e6029452e856d00062e02052c0a514be16442f28a56814b190c52c84e500fe18c405240ab8c8a08cc01e40a59b6200f2044c00f007502061fe803280a3158c019403b809200ec0138050807701240be84810952128c01d81b680a336fc336868d0cde18ac024805d02f200240be805b0066014401c83a300260a2404080310a290206024817909da112c29b846880cf094441c4051809205e40b1855d02ca0144071824f04a2012432188c680b7058c5d38b9480a3012405682510271012603f802380121aba00ec44b09da042c3a48e9d16a60c34290871d02a62f840118b83003a19ca019c03300ce01246f8403380660022020c1111bb500ce019805100ce0f240208a670b72360443b822d12e901460338a63047a00ce02d80b1006602040288049000e35d4044408180a2020402d8049000d0206024808110a6016c052408180a202ac040804900b6129403389751bfa19bc33a85fb0b9e190c0b188fb02ca052412189d680cf012403340ab8092016c0974081809202ac04040b1809202ae03f805081030124044805b80a2016c04080b10156219447387670a0a283a055c03300b602ac6ba8a1301630024028803300b6020405580b11b7e19bc2e0844b09da3a740b18d7504aa134c0198555199a025401a821f016a171412988d109ce26c205ac2431266058446840b186fa0a9400440ab80b602ac0588051012e36fc3378655010202d40198011802202f62df81310c4502d649b8b2f032a072c59640b180a2020405881a3115502c62818051012e36fc33a85cf0102376406340ab80b6020402880ab1422219477b88e68157016c0198a130de6004453c8ed88103190c028405b837200ca028ca15015601265fc80338066012411e80510066016c4ba8877045a299a02dc06700a30144019805b017a0614111857319a6059432785890b7200d459081ef016a0ebc45440518066016c02884530101014645389ad045a2c92019c03300a22c8a055c25313650146019805114da261c02440518066093c50a4049806601440be805b017a06a41178049073602ac1ce80cf01622bec2f68b1a819f227c2f688a4816308bc007817d094202c406d803d041605ec4d040b182fa0a34117824d006a2c842728102815706a400780aa809306a400780490157224c4ca822d15a50126004800f031600240078049019e1f7a024c17d015608bc00480bd07ee012412880b1185629541348a66809300240078048816316dc0a58a6a81570024007805b01133c644d6405b80b639dc02d8e0509f600cc04480ab00ee2cca055c0b1001e022405581b7165a08b44d840b180b60aac117808900b600cc2848b328113016c0b88033017a145c0448c21054a120425786e5023e2b645ab8b310ab202c2044c05b02e238140fe81ff0a2e08bc099405b806602f402d808901be24e44578b33024e047c56c85590a1a069206fc08900b602f4257825d03063c842e18ec1006a107406f80fb0ab2224c5698ac3091e2f9207dcb1d114a143449740df806a2b5c57f8b2f165a08c42ac856706a90226004803301be022407d80ff035229b207dc03301be022407d8027023d03ee06f8089001e03ec1138251111d03ee128839881bf0024007818a814b)) (q (ReplayFast.packedGroup 6 0xdc13180e100aa0a646df80330cde18ec0b680950086097c09280f516ba021a011c001000e000c011806700fa058c1a182fd0896038402a8dbf006619bc31d81db03be103479a808880470004001857902a9007e0dc8002800f2fe4001400582da2f0c00f81bb1755000e0008591000a1794044800513da000c00080130af2088400386431c1609b44e88085011e34cc0b480d7013618fc26c81bd0991006e39e8bc90b7e2222003c0050006022402289ed0406004c2bc8083002e093c5378d33033e008a002c0890006000403a800109de013c04489ed00060644336868d0cde004c2aa80050f46001c01a85c50036016c1ca401b800a000c3d18555032219bc04489ed000e00d42e2800109de013c161844b006602244f68035032219bc31d80010b22058c08480c505fa00f46278cfe800f022400084ef0b2208dc0038061054a0772002c00109de013c04480030b22001411b80070896058c0628090800f079c00182030af212d40b94005800213bc0278003032219b43468013000a01ac02d830d07fa15341f4840d1c6e2ce2002c003000a3b7c06d8e36800b0004009800508962ce2002c00109de013c04489ed00061644009800505fa042459c400580660644337863b002615e40418b3903be058c0628230800702240008003000a0a9412a800b0a5d00160018643000e001446b82511201001600280030c86001c6d6816302ca1574044801b04a21f944608a831b7e139c33789ed196200e200dc00100ba25ec05089c6800f01743fb86790bfe000c0b181650c862124158800704b22322003c00302c6059402e8849000a3b7c09c897e800b0264001c0130d5e000c00084f1028a0224009822b019a09bc03681ea8007004c00181eb136a07ec0ec400380021b5400085910026076446a89bf0bca3b7c4e14001800a16140038003006a0014000809700ba006c024803b0d3a0e14149802513d2253a012cef711da094c46b401b800e000c002800100ba190c04b803b1b7e19d42ee801b06762efc012825311b5006e2ae8035012e006c023824317da139c12989ca808f3b7c517401b9b7e19d42ee803509c62efc00d8384807700ec05e807e804b1444463401b8a223582003cbf90002190c0018007032219bc01a805d0aaa006c02385c480371e940c985b0800f00140008063011207bc76c8044800b00043218089000e064433780030aaa01344f68045006a2a342e284d1049e006a001c0050092000401880250af213e4201800301120a9469b8e4d1b4a355c17a83cb03e5001600280498c86000201bc9ed007500960268987011100161fc80010b2613e40028b61000d00160008089068e0f2c07580908007058c000c08913da004c05280010006009401b8089130e2ff2001c02500060004052809700ba012462e805d014a00040018025006e004c08683f710621e8477b80051065012601b8097002624645738c5d1dee04340028ae8806f00d400980970f9e3172012c0030002004c36080a7128d0016159808880070004052805d002600143e78003128e028c037824f1319000e01b8003012e0f8c009810d0b260fc402483f712322b9c77b8ae90d9a1ac401240498b26004c41887a11dee20cc3668ddc806f00d40098003012e00dc3e783e2806f20fc4a38003012e004c011898d049e028a011cbc904c202140284005802631ec0098265004500060528013012e36fc33880370002012459b80131062004c5a680890806004c57383f70aaa37dc0038a7b1c4a34cc0024049802631fc4f68022806f029405480010112025c6df866d0d1a19bc27e89ed027a099432c863b002600cc08680491a6600da024c0330b46103c04681c2806f004c2aa8813140a00dc443400189ee02a404485e508060cdc78f83cb009238ec07c80008153029404b8dbf0cde005c05480890026155441389ed006a1da4061824f14dd02a60098c4a814b2fe40dc80068147288c27188ea81330224321804480ff011401d407d800e112c6a9803a80cf333401d405d802601f402e885700fa017403f86430132019c41e40998aba022401881b70bee0f2c0b18165000e190c273809906fa36fc071866f007221f471b840d1eaa1e041034099854a022203fc07d1e2e017603e8089001601fc0b1864302ea05b402e84290dd206dc1be8e33108a139c2c2803501ca317203fc0890026261c458407d80fa2f240428585032219bc3158d331c66228401a811c80fb004c03e887b10f2190c018883d10fa3b7c0db407d802621a45fc80890c8634cc048816302ca190c5fc8203011201f402281b680fb21142ae8013116221e407181f9116901860ba8162802b13c40f281c08027004c04489ed00c201fc0c8866f0c8a080c22a8bf913a20594734801510c61a943a186ff017e1a6a00ac07f04060644337864500c227440b28e691c1602145fc8013011227b427e8297002a34cc05c80030cde18ac0198e6f00fa27fc4048f2f15e5005604482971c1602144e8822117f227b40f781910cda1a34337862b09fa3c7401980991b4e005433f814d09fe2e2c0018e6f154900560198297010a27b40c8866f0c5615e46ab8283062e063c26580148133022427e8f1d00660a5c705808513da0644337862b0af203f419086210506063c00ac0031cde020a009c06100fe004c7b789d10762) (ReplayFast.packedGroup 6 0x32a022c05b0ab200640188035002216bc2ed84f701320a2402280f880b7006402d8289019a13dc0408327063e024443140659742038a02dc0cd003200c402d8bf901c5016e01a80110c62035a022c63d01e900c604585bd011a39c200cc0fd00b600c4724801901b613d400880451712022c03283f30185019601880c70b5e0afc373824f0079011601880c7003a011407a405b837e006600c80c70062028a00cc0db00b60064009405b8072019c06d84f50b22016c5c480350089016e033803901b60074022c09301f10066033803902ce00440528195036a17f4302823301f1005607f807680230054008886b019a00640074011808a004406384e900d5011600880c709c2004c2c885e5002b00640048015013d00660228011018e13a402d801904a6013402d806f049e019a02ac98f019901261298024808b006443580cd003221ac00880c709c2004c26e8e0b13a2023c04e8169013602c470e84130649006600a80450092006400a80628033004406384e100260064079806d10c501161298054802301d400880450111004600a80af01ce028400880f300ca098c04a821f04a60122050c0150142093c07340a1815e0284062806681cf02bc02a805b018b35d42718012808b0a9402284ad19b901d600a8055002a031400984e300ea03cc07780150201031600a80c501ce164426e8055046e0402073c01500c6031607680888007039c001401581d2005427280c7018a03be03e800281d3005426f80130b22139c26e823700d5005600a84e701f9005627280c709be004c22580c50a2e05c400a400382e207b400184d881cf112c1e1816b0a69038627e8081064903760b889d08133020404c831e81af062400940b1880602c412780a28163100c00b40ad97f20332053c3f31a41027e050824f00a900ce1f6803281330c340194091861200ca046c3f90065022e2c9803280fb07c4056406d89de01b2039c4f1028901061fa81168077155c2044027830a1622010c451013d007e4278032803b00744f6817d01f2042400f832b07520cfc35d80c7051200cc1fa807d012213d42de802113e5007e00e80f902120fc42cc85650116031c00f80270b7a13d44f680f90082103401d89ed02fa121c2da86910c8a044c0398e6680830d044f6817d090e35645b6852517060bf408c80130dc2141c06e40278212007c2de84f5003a27b40be80f90116031c2b2803307ea03ec0778027007713fc0ac40279bd61a542da401f803a27b40be80f90116031c2438099003e00cc1fa80fb0081007e04c801d13da05f407c808b018e121c00f83f104fe02340098027057600ec05382d702b50266045801d13da05f400f80f907e216642ca8055012202c410c82bb006609fc013808d89de0c3412d402781ae0b04013408b803a042c084407d8b32121c73386450cba061a013c4b30bb233d200fc01f00660fd4013804280e3093c023402780660fd400e825318fe009200fc109003a13f42c98be9019a31fc00ec027021201c40638031003a007a038c0710026022c0b38099011a0fdc03e409981c2042404c82e5003d026627e807100260fc42cc849b0a062524089865c80e3038408483f1181a13bc1868099003e039c0388057063501c6038830d17c20fa4206866101f1039e070830d09de0fc412d409981c213bc19b810881170384084808b0e36007a045c5031df5007e00f83f70121009e04c83f700450076045802701c213e428b84bb003a035c28b84bb02fa06ac07c810901c20fc416080e70d0e0b2c67a80e907ee03ba073c517097605f40d5861919ea0b6c62f80e719ed022e07c8109004e038428b8599054a396461282fd0026035c086808b091e0fdc04c410d981619543a9410b93da00840ea4109806a27b4004800f01460944030407380e6004a05ac00f0199022600780090199005600a81ed0006068426c405d89020a24188401380ba004c12780888003000405a40c78002031a078c00101e1040e000819c80cb000403241018002063207fc001039d022e000808a81fb000414240ef800203ba07dc001199103e600081a481eb00041c540f3800217a2075c0010c1903a600083fa81cb000423f40e380020902070c001023d0066000801881bf000413540db8002091a03dc00100f5035e0008b5681a300046da40cd8002057a062c001083d030e000890a817f000475640bd80021daa05cc0010e8d02c60008b18815300044d440a780022822052c00113c5028e0008a7681430004545409980021e4204bc001105d02460008836811b00043d4408980022a22042c0011301020e000899e80ff000445c407d8002248203ac00112ad01ae000894280cf0004483406380022d1a030c001137901760008a3080b700044794055800228ca028c00112d9013e0008a00809b000446e40498002273a023c0010fd5010e00087d6807b0004438403b800224b201cc001110500de000885e804b00043e040238002227200fc00115ed004e00083dc800f05ec5de400389f20a7c08d40018002190c001801317f2007c35740018046001c00180010b22004c012803712ca270c127845b12f100de01180030026094c12881b913b500960128023000e004c2394025800e004c0118edf1442094c4df4023800e000c00085791d3a112c01185c11aea058c1a182fd0816))) (q (q (ReplayFast.packedGroup 5 0x2f545e8865b1795001e009800501f21414001800b00f6001c008859e8027005407c8005091e38cc03f400181f20014282800080170054001800517f23b6409f8123030203e406880018002001400380030016123c129804d0106090c2ac84d48017007c000400980d235e2000c0050012004c281804f0ab2001c0018011001619742e2800100f5002e002801100321472000c03d002a08ac5fc800100a1002600a86d5002d001e00a8e330069000e00a80050a2e13f400485591c9202e4011817100061cf407c80df00b20b0400380828013005403e800900360bf400580731566007401081bd01b23492010c0150012006c17e800b156601f403980250641007e1298036803b00540058073000a145c1f28009004215446de400b803e012c00a807d003a002c040801b05fa002409b8025852e349200fc00b00360bf4070401d89fa05bc0fa400b802a00244c38013000a007c0b28171018e002c24d807e8017002c00e8e79002e091404b401f80360bf400a807d09fa00240028053038e015c00f854f03fa2d2c063829704ce3b6c15c80bf1a8203e200fcdbd0029006e002800b003a004401280290026006c12285af0bbe302c07c401b802a13f400d801f002d00a600a84fd0036007c25f807901e2094c00b4025802a13f40058043004a01e40244025800a145c00a80130206094c012873d02ca05c406380e501a5006e00580150012006c4c380968037005471980870036091400b401b8022029c07b801680171c3400a4005807200ec018800500fe0054004886b0e7a048c0ff8a79018e07a40058569002203e40008489010602a402680eb0c390016018807f007200ec018800500020182002c01510d6006c00a800910d602f4002400b802a002400583b9007e12b4014802f1c9500fe00a8009077221ac064812300822e7c6de83e5058a00fc060866a8083005443580c9024606e403d80c700120ee40058035002205945d580410aa2152c2a28105147603e4220841105f5010600a800910d606e410080c9024601ec1dc866b01aa0104163890e8083031c01a80150012004417c80ab00ba03e201dc22b002900e603180319c66005600a809f018602b40188047049e010a018c031014a00e40b28040807302b4071801d007203e401d80cd01ba031a020c25313a2021201cc5590072019c28680f88063004439a865d01ea344c07c4019807a123c07c40158022006400a8e49008a02b400e80e30086171c2f18055008200c400b4045819a2fe40388019002a392402280cd0022263c08a40458032005406380450185005627b8014808b033400c800f008a038c032840b0d72) (ReplayFast.packedGroup 2 0xf2474d8e3304760eb4357802b02f6002c31b8d23002208cc096864c80232eb44bf400b8002000c2dc83c90b1614fc68a40038002001c71985ed039a000c0d483cd03b6033c61f400786460002002c1b10001000e016822f0003000c00089ed0169000e2c28001802a000c0028001043e03e42828013000e)) (q (ReplayFast.packedGroup 1 0x2fe405b80b3020e009c66985a10b5200340a88dfb1746017c00484d90a620f640194007800208a400740058c1e000e00080031802001c0028755095e) (ReplayFast.packedGroup 0 0x208bc000819b000200140f78573042e001c00182150176))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25284 : (runProg 6 (evenMask 217) (s25284,get4 s25284 0) p25284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h28 h31 h40 h48 h63 h64 h76 h84 h90 h93 h94 h102 h104 h115 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u6 := (R u40 (R u8 (R u7 Z338 7) 8) 40)
  have u4 := (R u40 (R u8 (R u7 Z341 7) 8) 40)
  have u16 := (R u40 (R u8 (R u7 Z343 7) 8) 40)
  have u24 := (R u40 (R u8 (R u7 Z344 7) 8) 40)
  have u12 := (R u76 Z546 76)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25284 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z5013,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5549 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u126 Z2386 126),(R Z6760 u4 4),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3534⟩,⟨⟨(R u65 Z431 65),(R Z5124 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1701 65),(R Z5643 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2666,(R (R Z7296 u16 16) u24 24),Z2666,Z2666⟩,Z3874⟩,⟨⟨Z629,(R Z5242 u115 115),Z629,Z629⟩,⟨(R (R (R Z1894 u5 5) u38 38) u39 39),(R Z5796 u48 48),(R (R (R Z1894 u5 5) u38 38) u39 39),(R (R (R Z1894 u5 5) u38 38) u39 39)⟩,Z2826,(R Z4412 u93 93)⟩,⟨⟨(R Z964 u84 84),Z5441,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2213,(R Z6056 u6 6),Z2213,Z2213⟩,(R (R Z3097 u28 28) u64 64),(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5032,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5572 u93 93) u115 115),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2450 u127 127),(R Z6806 u4 4),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3661⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5158 u48 48) u84 84),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1746,Z5677,Z1746,Z1746⟩,⟨Z2682,(R Z7587 u24 24),Z2682,Z2682⟩,Z4100⟩,⟨⟨Z693,Z5275,Z693,Z693⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5820 u48 48),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,Z2911,Z4460⟩,⟨⟨Z1056,Z5473,Z1056,Z1056⟩,⟨Z2250,Z6284,Z2250,Z2250⟩,(R u126 Z3195 126),Z4931⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5063 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u62 Z1504 62),Z5594,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u57 Z2509 57),(R (R Z6845 u4 4) u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3763⟩,⟨⟨(R u76 Z573 76),(R (R Z5184 u84 84) u115 115),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1791 u3 3) u39 39),Z5753,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2722,(R (R Z7695 u24 24) u28 28),Z2722,Z2722⟩,Z4196⟩,⟨⟨(R u76 Z796 76),(R Z5295 u48 48),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u121 Z2115 121),(R (R Z5845 u48 48) u115 115),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2955 121),Z4568⟩,⟨⟨(R Z1124 u94 94),Z5495,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u76 Z2281 76),(R Z6456 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3306 126),Z4964⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5102 u84 84) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1652,Z5623,Z1652,Z1652⟩,⟨Z2590,(R (R Z6907 u6 6) u28 28),Z2590,Z2590⟩,Z3829⟩,⟨⟨(R u76 Z589 76),(R Z5223 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u40 Z1830 40),(R Z5771 u48 48),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u62 Z2777 62),(R Z7764 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4348⟩,⟨⟨(R u65 Z856 65),(R Z5423 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2161,(R Z5964 u4 4),Z2161,Z2161⟩,(R u57 Z3021 57),(R Z4652 u48 48)⟩,⟨⟨(R (R Z1231 u72 72) u84 84),(R Z5518 u93 93),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R Z2319 u61 61),Z6672,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3430,(R Z4984 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5017,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1341,(R Z5557 u93 93),Z1341,Z1341⟩,⟨(R u126 Z2393 126),(R (R Z6779 u4 4) u16 16),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3613⟩,⟨⟨Z458,(R Z5132 u84 84),Z458,Z458⟩,⟨Z1712,Z5648,Z1712,Z1712⟩,⟨Z2670,Z7337,Z2670,Z2670⟩,Z3878⟩,⟨⟨Z647,Z5252,Z647,Z647⟩,⟨(R u102 Z1902 102),(R Z5800 u48 48),(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z2854,Z4430⟩,⟨⟨(R Z969 u115 115),(R Z5447 u48 48),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2226,Z6188,Z2226,Z2226⟩,(R Z3119 u122 122),(R Z4909 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5037 u48 48) u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u76 Z1430 76),(R (R Z5577 u93 93) u115 115),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2481,(R Z6814 u4 4),Z2481,Z2481⟩,Z3707⟩,⟨⟨Z493,(R (R Z5167 u84 84) u115 115),Z493,Z493⟩,⟨Z1752,(R Z5687 u48 48),Z1752,Z1752⟩,⟨Z2686,(R Z7593 u28 28),Z2686,Z2686⟩,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R Z703 u94 94),Z5281,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5825,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R Z2925 u104 104),Z4478⟩,⟨⟨(R Z1074 u93 93),Z5479,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2269,(R (R Z6308 u16 16) u24 24),Z2269,Z2269⟩,(R u126 Z3202 126),Z4935⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5071 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u62 Z1516 62),(R Z5610 u48 48),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u57 Z2522 57),(R Z6859 u4 4),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3780⟩,⟨⟨(R u76 Z577 76),Z5209,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1802,Z5757,Z1802,Z1802⟩,⟨Z2735,(R Z7715 u24 24),Z2735,Z2735⟩,(R Z4236 u115 115)⟩,⟨⟨(R Z808 u72 72),Z5300,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R u121 Z2123 121),(R Z5854 u115 115),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2959 121),Z4590⟩,⟨⟨(R u71 Z1158 71),(R Z5501 u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2285,Z6492,Z2285,Z2285⟩,Z3321,(R Z4970 u93 93)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5109 u84 84) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1656 u94 94) u95 95),Z5628,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R Z2607 u122 122),(R (R (R Z6982 u6 6) u24 24) u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3839⟩,⟨⟨(R u76 Z593 76),(R (R Z5228 u48 48) u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1854,Z5776,Z1854,Z1854⟩,⟨(R u62 Z2790 62),Z7799,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4360⟩,⟨⟨(R u90 Z895 90),(R Z5427 u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z2185 u122 122),(R Z5980 u4 4),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4666 u48 48)⟩,⟨⟨Z1235,(R Z5524 u93 93),Z1235,Z1235⟩,⟨Z2342,Z6712,Z2342,Z2342⟩,Z3458,Z4988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5022 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1387,(R Z5562 u93 93),Z1387,Z1387⟩,⟨Z2428,(R (R Z6785 u4 4) u16 16),Z2428,Z2428⟩,Z3632⟩,⟨⟨(R u76 Z470 76),(R Z5136 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1734 u38 38),Z5666,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2674,(R (R Z7437 u16 16) u24 24),Z2674,Z2674⟩,Z3882⟩,⟨⟨Z652,Z5256,Z652,Z652⟩,⟨Z1914,(R Z5807 u115 115),Z1914,Z1914⟩,(R Z2874 u115 115),Z4438⟩,⟨⟨(R (R (R Z996 u4 4) u24 24) u28 28),Z5452,(R (R (R Z996 u4 4) u24 24) u28 28),(R (R (R Z996 u4 4) u24 24) u28 28)⟩,⟨Z2237,Z6224,Z2237,Z2237⟩,(R u126 (R u121 Z3155 121) 126),(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5043,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u76 Z1439 76),(R Z5582 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2490,(R (R (R Z6829 u4 4) u24 24) u28 28),Z2490,Z2490⟩,Z3716⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z5172 u48 48) u84 84),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u102 Z1756 102),(R Z5693 u115 115),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2709,Z7612,Z2709,Z2709⟩,(R Z4160 u84 84)⟩,⟨⟨(R u71 Z740 71),Z5286,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2021 71),Z5833,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2929 u104 104),(R Z4496 u115 115)⟩,⟨⟨(R Z1098 u24 24),Z5485,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2273,(R Z6348 u16 16),Z2273,Z2273⟩,(R u63 (R u31 Z3230 31) 63),Z4956⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5092 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5614,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u121 Z2550 121),(R Z6866 u4 4),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3787⟩,⟨⟨(R u76 Z581 76),Z5214,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1816 u115 115),Z5762,(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R Z2744 u61 61),(R Z7732 u24 24),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z4320⟩,⟨⟨(R u65 Z840 65),(R Z5305 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2136,Z5860,Z2136,Z2136⟩,(R u121 Z2963 121),Z4608⟩,⟨⟨(R u71 Z1171 71),(R Z5509 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2289,(R Z6561 u28 28),Z2289,Z2289⟩,Z3337,(R (R Z4974 u93 93) u115 115)⟩⟩,⟨⟨⟨Z387,(R (R Z5113 u84 84) u93 93),Z387,Z387⟩,⟨(R u1 Z1666 1),(R (R Z5633 u48 48) u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2612 u122 122),(R Z7097 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3860⟩,⟨⟨(R u76 Z597 76),(R Z5232 u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1865 u104 104),(R Z5781 u115 115),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u126 Z2807 126),Z7828,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4376 u93 93)⟩,⟨⟨(R u90 Z908 90),Z5433,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2189,(R Z6004 u4 4),Z2189,Z2189⟩,(R u121 Z3047 121),Z4684⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R Z5528 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2348,(R (R Z6733 u4 4) u16 16),Z2348,Z2348⟩,Z3512,Z4994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5027,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1391,(R (R (R Z5567 u48 48) u93 93) u115 115),Z1391,Z1391⟩,⟨Z2438,(R (R Z6790 u4 4) u16 16),Z2438,Z2438⟩,Z3645⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z5153 u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1740,Z5670,Z1740,Z1740⟩,⟨Z2678,(R Z7491 u28 28),Z2678,Z2678⟩,Z4064⟩,⟨⟨Z679,Z5271,Z679,Z679⟩,⟨(R u102 Z1960 102),Z5814,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u40 Z2881 40),Z4448⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5467,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2241,Z6248,Z2241,Z2241⟩,(R u62 Z3191 62),Z4925⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5058 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u31 Z1458 31),Z5590,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R Z2504 u104 104),(R (R Z6840 u4 4) u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3733⟩,⟨⟨(R u76 Z526 76),(R (R Z5176 u48 48) u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1765,(R Z5699 u115 115),Z1765,Z1765⟩,⟨(R (R Z2716 u84 84) u115 115),(R Z7650 u28 28),(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,(R (R Z4172 u84 84) u115 115)⟩,⟨⟨(R Z754 u95 95),Z5290,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u57 Z2086 57),(R Z5840 u48 48),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2945 57),Z4506⟩,⟨⟨Z1103,(R Z5490 u48 48),Z1103,Z1103⟩,⟨(R u76 Z2277 76),Z6440,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u126 Z3302 126),Z4960⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z5097 u84 84) u115 115),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5619,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2581,(R Z6878 u4 4),Z2581,Z2581⟩,Z3806⟩,⟨⟨(R u76 Z585 76),Z5218,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1820,Z5766,Z1820,Z1820⟩,⟨Z2770,(R Z7752 u28 28),Z2770,Z2770⟩,Z4336⟩,⟨⟨(R u65 Z849 65),(R Z5418 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2154,Z5869,Z2154,Z2154⟩,(R u62 (R u57 Z2971 57) 62),Z4628⟩,⟨⟨Z1212,(R (R Z5514 u48 48) u93 93),Z1212,Z1212⟩,⟨Z2310,Z6632,Z2310,Z2310⟩,Z3424,Z4979⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R Z5120 u48 48) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1694 65),(R Z5638 u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z7253 u28 28),Z2632,Z2632⟩,Z3864⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z5238,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R Z1869 u104 104),(R Z5789 u48 48),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u126 (R u102 Z2815 102) 126),(R Z4400 u93 93)⟩,⟨⟨Z917,Z5437,Z917,Z917⟩,⟨Z2204,(R Z6024 u4 4),Z2204,Z2204⟩,Z3071,(R Z4704 u115 115)⟩,⟨⟨(R u90 Z1316 90),(R Z5543 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u126 Z2377 126),(R (R Z6749 u4 4) u16 16),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3524,Z4998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5014 u48 48),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5552 u48 48) u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6766 u4 4),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3591⟩,⟨⟨Z436,(R Z5125 u84 84),Z436,Z436⟩,⟨(R u65 Z1703 65),(R Z5644 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,(R (R Z7297 u16 16) u28 28),Z2667,Z2667⟩,Z3875⟩,⟨⟨Z632,Z5243,Z632,Z632⟩,⟨(R u102 Z1898 102),(R (R Z5797 u48 48) u115 115),(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R u63 Z2827 63),(R Z4416 u93 93)⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z5444,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z2220,(R Z6100 u6 6),Z2220,Z2220⟩,Z3105,(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5033,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1424 90),(R Z5573 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2451 u127 127),(R (R Z6808 u4 4) u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3663⟩,⟨⟨(R u90 Z483 90),(R (R Z5160 u84 84) u115 115),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u102 Z1749 102),(R Z5680 u48 48),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2683,(R Z7589 u28 28),Z2683,Z2683⟩,(R Z4104 u115 115)⟩,⟨⟨(R Z699 u94 94),(R Z5278 u48 48),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5821 u48 48),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,Z2913,Z4462⟩,⟨⟨(R Z1070 u93 93),(R Z5474 u48 48),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2256,Z6292,Z2256,Z2256⟩,(R u126 Z3197 126),(R Z4932 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5065 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u62 Z1509 62),Z5596,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2512 57),(R (R Z6846 u4 4) u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3775⟩,⟨⟨(R u76 Z574 76),(R (R Z5185 u84 84) u115 115),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1792,(R Z5754 u48 48),Z1792,Z1792⟩,⟨Z2723,(R (R Z7696 u24 24) u28 28),Z2723,Z2723⟩,Z4204⟩,⟨⟨(R u76 Z797 76),(R Z5296 u48 48),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u121 Z2117 121),(R Z5847 u48 48),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2956 121),Z4576⟩,⟨⟨(R Z1126 u94 94),Z5496,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2282,Z6468,Z2282,Z2282⟩,(R Z3315 u127 127),(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z5103 u84 84) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5625 u48 48),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2596,(R Z6920 u6 6),Z2596,Z2596⟩,Z3830⟩,⟨⟨(R u76 Z590 76),(R Z5225 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u40 Z1835 40),(R Z5772 u48 48),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u62 Z2781 62),(R Z7765 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4350 u115 115)⟩,⟨⟨Z859,(R (R Z5424 u48 48) u93 93),Z859,Z859⟩,⟨Z2162,(R Z5968 u4 4),Z2162,Z2162⟩,(R u57 Z3022 57),(R (R Z4654 u48 48) u115 115)⟩,⟨⟨(R Z1232 u72 72),(R Z5519 u93 93),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R Z2320 u61 61),Z6692,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3443,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5018,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u31 Z1353 31),(R (R Z5559 u48 48) u93 93),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R (R Z6780 u4 4) u16 16),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3616⟩,⟨⟨(R Z462 u12 12),(R (R Z5133 u84 84) u115 115),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1720,Z5650,Z1720,Z1720⟩,⟨Z2671,(R Z7360 u28 28),Z2671,Z2671⟩,Z3879⟩,⟨⟨(R Z649 u93 93),(R Z5253 u115 115),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u102 Z1903 102),(R Z5802 u115 115),(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2855,Z4432⟩,⟨⟨Z974,Z5448,Z974,Z974⟩,⟨Z2232,(R Z6196 u28 28),Z2232,Z2232⟩,(R Z3120 u122 122),(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5038 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5578 u93 93) u115 115),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2484,(R Z6817 u4 4),Z2484,Z2484⟩,Z3708⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z5168 u84 84),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1753,(R (R Z5688 u48 48) u115 115),Z1753,Z1753⟩,⟨Z2703,(R Z7594 u28 28),Z2703,Z2703⟩,(R Z4138 u84 84)⟩,⟨⟨(R Z704 u94 94),Z5282,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u71 Z2016 71),(R Z5828 u115 115),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2926,Z4482⟩,⟨⟨(R Z1075 u93 93),(R Z5481 u48 48),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2270,(R Z6324 u16 16),Z2270,Z2270⟩,(R u126 Z3207 126),(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5088 u84 84) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u62 Z1520 62),Z5611,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2538 121),(R Z6861 u4 4),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3782⟩,⟨⟨(R u76 Z578 76),Z5210,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1813,Z5758,Z1813,Z1813⟩,⟨Z2738,(R Z7717 u24 24),Z2738,Z2738⟩,Z4248⟩,⟨⟨(R u1 Z814 1),Z5301,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2125 121),(R Z5855 u115 115),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2960 121),(R Z4594 u48 48)⟩,⟨⟨(R u71 Z1161 71),Z5503,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2286 76),(R (R Z6493 u24 24) u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3323,(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R (R Z5110 u84 84) u93 93) u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1658 u94 94),Z5629,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2608 u122 122),(R (R Z6990 u6 6) u24 24),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3854⟩,⟨⟨(R u76 Z594 76),(R Z5229 u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1859,Z5777,Z1859,Z1859⟩,⟨(R u126 Z2800 126),Z7801,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4364⟩,⟨⟨Z897,(R Z5428 u93 93),Z897,Z897⟩,⟨(R Z2186 u122 122),(R Z5984 u4 4),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z3032 57),(R Z4668 u48 48)⟩,⟨⟨(R u57 Z1248 57),(R (R Z5525 u48 48) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2344,(R (R (R Z6716 u4 4) u6 6) u16 16),Z2344,Z2344⟩,Z3500,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5023,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1388 u95 95),(R Z5563 u93 93),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2429,(R (R Z6786 u4 4) u16 16),Z2429,Z2429⟩,Z3637⟩,⟨⟨(R u90 Z472 90),(R Z5149 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1735 u38 38),(R Z5667 u115 115),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2675,(R (R Z7440 u16 16) u24 24),Z2675,Z2675⟩,Z3883⟩,⟨⟨Z658,Z5268,Z658,Z658⟩,⟨Z1923,(R Z5808 u115 115),Z1923,Z1923⟩,(R (R Z2876 u115 115) u127 127),Z4440⟩,⟨⟨Z1023,Z5464,Z1023,Z1023⟩,⟨Z2238,Z6232,Z2238,Z2238⟩,(R u126 (R u121 Z3156 121) 126),Z4922⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5044,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u31 Z1448 31),(R Z5584 u93 93),(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨Z2493,(R (R Z6832 u4 4) u24 24),Z2493,Z2493⟩,Z3722⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5173 u48 48) u84 84) u115 115),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u102 Z1757 102),Z5695,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2713 u115 115),Z7616,(R Z2713 u115 115),(R Z2713 u115 115)⟩,(R (R Z4162 u48 48) u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z5287 u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2022 71),Z5835,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2930 u104 104),Z4498⟩,⟨⟨(R (R Z1100 u6 6) u24 24),Z5486,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2274,Z6404,Z2274,Z2274⟩,(R u63 (R u31 Z3231 31) 63),Z4957⟩⟩,⟨⟨⟨Z290,(R Z5094 u84 84),Z290,Z290⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5615,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u121 Z2551 121),(R Z6867 u4 4),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3789⟩,⟨⟨(R u76 Z582 76),(R Z5215 u48 48),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1817 u115 115),(R Z5763 u115 115),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2766,(R Z7741 u28 28),Z2766,Z2766⟩,Z4322⟩,⟨⟨(R u65 Z843 65),Z5307,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2141,(R Z5863 u115 115),Z2141,Z2141⟩,(R (R u121 Z2964 121) u122 122),Z4612⟩,⟨⟨(R u71 Z1174 71),(R Z5511 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2297,(R Z6564 u28 28),Z2297,Z2297⟩,Z3413,(R Z4975 u93 93)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5117 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1672 1),(R Z5634 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,(R Z7127 u24 24),Z2619,Z2619⟩,Z3861⟩,⟨⟨(R u76 Z598 76),(R Z5233 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1866 u104 104),Z5783,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z2809 126),Z7829,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4392 u93 93)⟩,⟨⟨Z909,Z5434,Z909,Z909⟩,⟨Z2194,(R Z6008 u4 4),Z2194,Z2194⟩,(R u121 Z3048 121),Z4688⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R Z5529 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u62 Z2354 62),(R (R Z6738 u4 4) u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3519,(R Z4995 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5029 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1392 u95 95),(R (R Z5568 u48 48) u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2440,(R (R Z6791 u4 4) u16 16),Z2440,Z2440⟩,Z3647⟩,⟨⟨(R u76 Z479 76),(R Z5154 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1741,(R Z5673 u48 48),Z1741,Z1741⟩,⟨Z2679,Z7571,Z2679,Z2679⟩,Z4074⟩,⟨⟨Z680,(R Z5272 u115 115),Z680,Z680⟩,⟨(R u102 Z1968 102),(R Z5817 u48 48),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u40 Z2884 40),(R Z4450 u115 115)⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z5468 u115 115),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2242,(R Z6256 u28 28),Z2242,Z2242⟩,(R u62 Z3192 62),Z4927⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5059 u84 84) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u31 Z1459 31),(R Z5591 u48 48),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R Z2505 u104 104),(R (R Z6841 u4 4) u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3735⟩,⟨⟨(R u76 Z529 76),(R (R Z5178 u84 84) u115 115),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1773,(R Z5700 u115 115),Z1773,Z1773⟩,⟨(R (R Z2717 u84 84) u115 115),(R Z7651 u28 28),(R (R Z2717 u84 84) u115 115),(R (R Z2717 u84 84) u115 115)⟩,(R Z4176 u84 84)⟩,⟨⟨(R u76 Z785 76),(R Z5292 u48 48),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u57 Z2089 57),(R Z5841 u48 48),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2947 57),Z4554⟩,⟨⟨Z1105,(R Z5491 u48 48),Z1105,Z1105⟩,⟨(R u76 Z2278 76),Z6441,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u126 Z3303 126),(R Z4961 u115 115)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z5098 u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1649,(R Z5620 u115 115),Z1649,Z1649⟩,⟨Z2582,(R Z6879 u4 4),Z2582,Z2582⟩,Z3823⟩,⟨⟨(R u76 Z586 76),Z5219,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u40 Z1823 40),(R Z5768 u48 48),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2771,(R Z7753 u28 28),Z2771,Z2771⟩,Z4340⟩,⟨⟨(R u65 Z851 65),(R Z5419 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2157,Z5890,Z2157,Z2157⟩,Z3018,Z4636⟩,⟨⟨Z1217,(R Z5515 u93 93),Z1217,Z1217⟩,⟨Z2313,Z6644,Z2313,Z2313⟩,Z3425,Z4981⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5121 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1695 65),Z5639,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,Z7277,Z2634,Z2634⟩,Z3866⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5239,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R Z1870 u104 104),Z5790,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u126 Z2816 126),(R (R Z4402 u93 93) u115 115)⟩,⟨⟨Z926,(R Z5438 u115 115),Z926,Z926⟩,⟨Z2207,(R Z6028 u4 4),Z2207,Z2207⟩,(R Z3092 u64 64),Z4712⟩,⟨⟨(R u90 Z1322 90),(R (R Z5544 u48 48) u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u126 Z2380 126),(R (R Z6754 u4 4) u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3528,Z4999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5015,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5553 u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u126 Z2390 126),(R (R Z6769 u4 4) u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3596⟩,⟨⟨Z440,(R Z5128 u84 84),Z440,Z440⟩,⟨(R u65 Z1704 65),(R Z5645 u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,(R Z7322 u28 28),Z2668,Z2668⟩,Z3876⟩,⟨⟨Z638,Z5244,Z638,Z638⟩,⟨(R u102 Z1899 102),(R Z5798 u48 48),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z2830 63),Z4422⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z5445,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z2222,Z6172,Z2222,Z2222⟩,Z3117,(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨⟨Z35,Z5034,Z35,Z35⟩,⟨(R u76 Z1426 76),(R Z5574 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2452 u127 127),(R Z6811 u4 4),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3668⟩,⟨⟨(R u90 Z485 90),(R (R Z5165 u48 48) u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u102 Z1750 102),Z5681,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2684,(R Z7590 u28 28),Z2684,Z2684⟩,Z4108⟩,⟨⟨(R Z701 u94 94),Z5279,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5823 u115 115),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,Z2917,Z4464⟩,⟨⟨Z1072,(R Z5476 u115 115),Z1072,Z1072⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6300 u16 16),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,(R u126 Z3198 126),Z4933⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5066 u48 48) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u62 Z1510 62),Z5608,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2518 57),(R (R Z6847 u4 4) u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3776⟩,⟨⟨(R u76 Z575 76),(R Z5190 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1793,Z5755,Z1793,Z1793⟩,⟨Z2729,(R Z7709 u24 24),Z2729,Z2729⟩,Z4206⟩,⟨⟨Z800,(R Z5298 u115 115),Z800,Z800⟩,⟨(R u121 Z2119 121),(R Z5848 u48 48),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2957 121),Z4580⟩,⟨⟨(R Z1127 u94 94),(R Z5499 u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u76 Z2283 76),Z6472,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3317,(R Z4967 u93 93)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5107 u84 84) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1654 u94 94) u95 95),Z5626,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2599,(R Z6931 u6 6),Z2599,Z2599⟩,Z3833⟩,⟨⟨(R u76 Z591 76),(R Z5226 u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1842 u4 4),(R Z5774 u115 115),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R u62 Z2783 62),(R Z7766 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z4352 u115 115)⟩,⟨⟨Z864,(R Z5425 u93 93),Z864,Z864⟩,⟨Z2180,(R (R Z5972 u4 4) u16 16),Z2180,Z2180⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4656 u48 48) u115 115)⟩,⟨⟨(R (R Z1233 u72 72) u84 84),(R Z5522 u93 93),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨Z2332,Z6701,Z2332,Z2332⟩,Z3445,(R Z4986 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5019,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1355,(R Z5560 u93 93),Z1355,Z1355⟩,⟨Z2401,(R (R (R Z6782 u4 4) u16 16) u24 24),Z2401,Z2401⟩,Z3619⟩,⟨⟨(R u76 Z467 76),(R Z5134 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1726,Z5664,Z1726,Z1726⟩,⟨Z2672,(R (R Z7413 u16 16) u28 28),Z2672,Z2672⟩,Z3880⟩,⟨⟨(R Z650 u93 93),Z5254,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u102 Z1905 102),Z5803,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R (R Z2872 u115 115) u127 127),Z4434⟩,⟨⟨(R (R Z992 u24 24) u28 28),Z5450,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2233,Z6208,Z2233,Z2233⟩,(R Z3121 u122 122),(R Z4913 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5039 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1433 90),(R (R Z5579 u93 93) u115 115),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2486,(R Z6822 u4 4),Z2486,Z2486⟩,Z3710⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5169 u84 84),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1754,(R Z5689 u48 48),Z1754,Z1754⟩,⟨Z2704,(R Z7595 u28 28),Z2704,Z2704⟩,(R Z4140 u84 84)⟩,⟨⟨(R u71 Z733 71),Z5283,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2018 71),(R Z5829 u115 115),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2927 u104 104),Z4484⟩,⟨⟨Z1076,Z5482,Z1076,Z1076⟩,⟨Z2271,(R Z6328 u16 16),Z2271,Z2271⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),Z4953⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5089 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u31 Z1554 31),(R Z5612 u115 115),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u121 Z2541 121),(R Z6863 u4 4),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3783⟩,⟨⟨(R u76 Z579 76),Z5212,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1814 u115 115),Z5759,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R Z2740 u61 61),(R Z7727 u24 24),(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R Z4314 u93 93)⟩,⟨⟨(R u1 Z817 1),(R Z5303 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2126 121),Z5857,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2961 121),(R Z4596 u48 48)⟩,⟨⟨(R u71 Z1165 71),Z5504,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2287 76),(R (R Z6496 u24 24) u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3327,(R (R Z4972 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5111 u84 84) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1659,Z5630,Z1659,Z1659⟩,⟨(R Z2610 u122 122),(R (R Z6999 u6 6) u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3858⟩,⟨⟨(R u76 Z595 76),(R (R Z5230 u93 93) u115 115),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1860,(R Z5779 u115 115),Z1860,Z1860⟩,⟨(R u126 Z2803 126),Z7813,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4372 u93 93)⟩,⟨⟨(R u90 Z899 90),(R Z5429 u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z2187 u122 122),(R (R Z5988 u4 4) u24 24),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u57 Z3033 57),(R Z4676 u115 115)⟩,⟨⟨(R u57 Z1251 57),(R Z5526 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2345,(R (R (R Z6721 u4 4) u6 6) u28 28),Z2345,Z2345⟩,Z3505,Z4992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5025,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1389 u95 95),(R Z5564 u93 93),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2432,(R (R Z6787 u4 4) u16 16),Z2432,Z2432⟩,Z3641⟩,⟨⟨Z473,(R (R Z5150 u48 48) u84 84),Z473,Z473⟩,⟨(R Z1738 u38 38),Z5668,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2676,(R (R Z7441 u16 16) u24 24),Z2676,Z2676⟩,Z3884⟩,⟨⟨(R Z675 u16 16),Z5269,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u102 Z1957 102),Z5811,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R Z2877 u115 115) u127 127),(R Z4442 u48 48)⟩,⟨⟨Z1032,Z5465,Z1032,Z1032⟩,⟨Z2239,(R Z6236 u16 16),Z2239,Z2239⟩,(R u62 Z3189 62),(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5052,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u31 Z1449 31),Z5588,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R Z2501 u104 104),(R (R Z6835 u4 4) u24 24),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3725⟩,⟨⟨(R u76 Z523 76),(R (R Z5174 u48 48) u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1758,Z5696,Z1758,Z1758⟩,⟨(R (R Z2714 u84 84) u115 115),Z7622,(R (R Z2714 u84 84) u115 115),(R (R Z2714 u84 84) u115 115)⟩,(R (R Z4164 u48 48) u84 84)⟩,⟨⟨(R u71 Z746 71),Z5288,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2023 71),(R (R Z5838 u48 48) u115 115),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2939 57),Z4500⟩,⟨⟨(R Z1101 u6 6),(R Z5488 u48 48),(R Z1101 u6 6),(R Z1101 u6 6)⟩,⟨(R u76 Z2275 76),(R Z6412 u28 28),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4958⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z5095 u48 48) u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u31 (R (R Z1574 u15 15) u23 23) 31),Z5617,(R u31 (R (R Z1574 u15 15) u23 23) 31),(R u31 (R (R Z1574 u15 15) u23 23) 31)⟩,⟨Z2560,(R Z6868 u4 4),Z2560,Z2560⟩,Z3803⟩,⟨⟨(R u76 Z583 76),Z5216,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1818,Z5764,Z1818,Z1818⟩,⟨Z2767,(R Z7746 u28 28),Z2767,Z2767⟩,Z4332⟩,⟨⟨(R u65 Z845 65),Z5308,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2147,(R Z5864 u115 115),Z2147,Z2147⟩,(R u62 (R u57 Z2966 57) 62),Z4614⟩,⟨⟨(R Z1177 u95 95),(R Z5512 u93 93),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2304,(R Z6565 u28 28),Z2304,Z2304⟩,Z3420,(R Z4976 u93 93)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5118 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1689 65),(R Z5635 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,(R (R Z7192 u16 16) u28 28),Z2620,Z2620⟩,Z3862⟩,⟨⟨Z599,Z5235,Z599,Z599⟩,⟨(R Z1867 u104 104),Z5784,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7832,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,(R (R Z4394 u48 48) u93 93)⟩,⟨⟨(R u90 Z910 90),Z5435,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2196,(R Z6016 u4 4),Z2196,Z2196⟩,(R u121 Z3060 121),(R Z4696 u115 115)⟩,⟨⟨(R u121 Z1276 121),(R Z5530 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2358 62),(R Z6741 u4 4),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3521,Z4996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5030,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1393 u95 95),(R (R Z5569 u48 48) u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2448 u127 127),(R (R Z6792 u4 4) u16 16),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3651⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5155 u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u102 Z1743 102),Z5674,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2680,Z7577,Z2680,Z2680⟩,Z4082⟩,⟨⟨Z683,Z5273,Z683,Z683⟩,⟨(R u102 Z1969 102),(R (R Z5818 u48 48) u115 115),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R (R Z2900 u24 24) u64 64),(R Z4452 u115 115)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5470,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2244,Z6268,Z2244,Z2244⟩,(R u62 Z3193 62),Z4929⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5060 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u31 Z1461 31),Z5592,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2506 u104 104),(R (R Z6842 u4 4) u28 28),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3739⟩,⟨⟨Z535,(R Z5180 u84 84),Z535,Z535⟩,⟨(R (R Z1787 u3 3) u39 39),Z5703,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R Z2718 u84 84),Z7672,(R Z2718 u84 84),(R Z2718 u84 84)⟩,(R Z4180 u84 84)⟩,⟨⟨(R u76 Z790 76),(R (R Z5293 u48 48) u115 115),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u57 Z2095 57),(R (R Z5843 u48 48) u115 115),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u57 Z2948 57) u61 61),(R Z4562 u48 48)⟩,⟨⟨Z1108,(R Z5492 u48 48),Z1108,Z1108⟩,⟨Z2279,Z6445,Z2279,Z2279⟩,(R u126 Z3304 126),Z4962⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5099 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1650,Z5621,Z1650,Z1650⟩,⟨Z2585,(R Z6881 u4 4),Z2585,Z2585⟩,Z3827⟩,⟨⟨(R u76 Z587 76),Z5220,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u40 Z1824 40),(R (R Z5769 u48 48) u115 115),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2772,(R Z7757 u28 28),Z2772,Z2772⟩,(R Z4342 u48 48)⟩,⟨⟨(R u65 Z853 65),(R Z5421 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2159,Z5906,Z2159,Z2159⟩,(R u63 (R u57 Z3019 57) 63),Z4640⟩,⟨⟨Z1223,(R (R Z5516 u93 93) u115 115),Z1223,Z1223⟩,⟨(R Z2316 u61 61),Z6652,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3427,Z4982⟩⟩,⟨⟨⟨(R u65 Z424 65),(R (R Z5122 u84 84) u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1698 65),Z5640,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z7289,Z2635,Z2635⟩,Z3868⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5240 u48 48),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1871,Z5792,Z1871,Z1871⟩,(R u126 (R u102 Z2818 102) 126),(R (R Z4404 u93 93) u115 115)⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5439,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z2208,(R Z6040 u6 6),Z2208,Z2208⟩,(R (R Z3093 u28 28) u64 64),Z4716⟩,⟨⟨(R u90 Z1328 90),(R Z5545 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6757 u4 4),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3530,Z5000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5016 u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5554 u93 93) u115 115),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6772 u4 4),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3608⟩,⟨⟨Z447,(R (R Z5131 u48 48) u84 84),Z447,Z447⟩,⟨Z1706,Z5647,Z1706,Z1706⟩,⟨Z2669,(R Z7333 u28 28),Z2669,Z2669⟩,Z3877⟩,⟨⟨(R Z646 u93 93),Z5245,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u102 Z1900 102),(R Z5799 u48 48),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u63 Z2836 63),Z4424⟩,⟨⟨(R (R Z968 u84 84) u115 115),Z5446,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z2224,Z6184,Z2224,Z2224⟩,(R Z3118 u122 122),(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5036 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1427,(R Z5575 u93 93),Z1427,Z1427⟩,⟨(R Z2453 u127 127),(R Z6812 u4 4),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3670⟩,⟨⟨(R u90 Z486 90),(R Z5166 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u102 Z1751 102),Z5683,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2685,(R Z7591 u28 28),Z2685,Z2685⟩,(R Z4132 u84 84)⟩,⟨⟨(R Z702 u94 94),(R Z5280 u115 115),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u102 Z1975 102),Z5824,(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2922,Z4474⟩,⟨⟨(R Z1073 u93 93),Z5478,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z6304 u16 16),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,(R u126 Z3201 126),Z4934⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5068 u84 84) u115 115),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u62 Z1515 62),Z5609,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u57 Z2521 57),(R Z6856 u4 4),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3778⟩,⟨⟨(R u76 Z576 76),(R Z5208 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1796,(R Z5756 u115 115),Z1796,Z1796⟩,⟨Z2731,(R Z7711 u24 24),Z2731,Z2731⟩,(R Z4226 u48 48)⟩,⟨⟨(R u76 Z803 76),Z5299,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u121 Z2121 121),(R Z5850 u48 48),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2958 121),Z4584⟩,⟨⟨(R Z1128 u94 94),(R Z5500 u115 115),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u76 Z2284 76),Z6484,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3319,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R (R Z5108 u48 48) u84 84) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5627 u115 115),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2602,(R (R Z6961 u6 6) u28 28),Z2602,Z2602⟩,Z3835⟩,⟨⟨(R u76 Z592 76),(R Z5227 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1848,Z5775,Z1848,Z1848⟩,⟨(R u62 Z2787 62),(R Z7768 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4356⟩,⟨⟨Z877,(R (R Z5426 u93 93) u115 115),Z877,Z877⟩,⟨(R Z2183 u122 122),(R Z5976 u4 4),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4662 u48 48)⟩,⟨⟨(R (R Z1234 u72 72) u84 84),(R Z5523 u93 93),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2336,Z6708,Z2336,Z2336⟩,Z3456,Z4987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5021,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u31 Z1358 31),(R (R Z5561 u93 93) u115 115),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u63 Z2413 63),(R (R (R Z6783 u4 4) u16 16) u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3620⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5135 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1732,(R Z5665 u48 48),Z1732,Z1732⟩,⟨Z2673,(R (R Z7436 u16 16) u24 24),Z2673,Z2673⟩,Z3881⟩,⟨⟨(R Z651 u93 93),Z5255,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1909,Z5804,Z1909,Z1909⟩,(R (R Z2873 u115 115) u127 127),Z4436⟩,⟨⟨(R (R Z994 u4 4) u28 28),Z5451,(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z2236,Z6212,Z2236,Z2236⟩,(R Z3123 u122 122),(R (R Z4914 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5040 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5581 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2487,(R Z6827 u4 4),Z2487,Z2487⟩,Z3713⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R Z5170 u84 84),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u102 Z1755 102),(R Z5691 u48 48),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2706,(R Z7596 u28 28),Z2706,Z2706⟩,(R Z4144 u84 84)⟩,⟨⟨(R u71 Z736 71),(R Z5285 u48 48),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2019 71),Z5832,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2928 u104 104),(R Z4486 u48 48)⟩,⟨⟨Z1081,(R Z5483 u115 115),Z1081,Z1081⟩,⟨(R u76 Z2272 76),(R Z6340 u16 16),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u63 (R u31 Z3229 31) 63),Z4954⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5090 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5613,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u121 Z2542 121),(R Z6865 u4 4),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3784⟩,⟨⟨(R u76 Z580 76),Z5213,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1815 u115 115),(R Z5761 u48 48),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R Z2741 u61 61),(R Z7729 u24 24),(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5304 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2128 121),Z5858,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2962 121),Z4600⟩,⟨⟨(R u71 Z1167 71),Z5506,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2288 76),(R Z6548 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3335,(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z5112 u84 84) u93 93),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u1 Z1663 1),(R Z5632 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u122 122),(R (R Z7000 u6 6) u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3859⟩,⟨⟨(R u76 Z596 76),(R Z5231 u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1864,(R Z5780 u115 115),Z1864,Z1864⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7822,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,(R Z4374 u93 93)⟩,⟨⟨(R u90 Z907 90),Z5431,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z2188 u122 122),(R (R Z5992 u4 4) u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z3034 57),Z4680⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5527 u93 93) u115 115),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2346,(R (R Z6724 u4 4) u6 6),Z2346,Z2346⟩,Z3509,Z4993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5026,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1390 u95 95),(R (R Z5566 u48 48) u93 93),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2434,(R (R Z6789 u4 4) u16 16),Z2434,Z2434⟩,Z3642⟩,⟨⟨(R u90 Z476 90),(R (R Z5152 u84 84) u115 115),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u102 Z1739 102),Z5669,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2677,(R (R Z7451 u16 16) u28 28),Z2677,Z2677⟩,(R Z4052 u84 84)⟩,⟨⟨(R (R Z678 u6 6) u16 16),(R Z5270 u48 48),(R (R Z678 u6 6) u16 16),(R (R Z678 u6 6) u16 16)⟩,⟨(R u102 Z1959 102),Z5812,(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z2878,Z4446⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5466 u48 48),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2240,Z6244,Z2240,Z2240⟩,(R u62 Z3190 62),Z4924⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5054,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u31 Z1450 31),Z5589,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R Z2502 u104 104),(R (R Z6838 u4 4) u24 24),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3729⟩,⟨⟨(R u76 Z525 76),(R (R Z5175 u48 48) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1762,(R Z5698 u115 115),Z1762,Z1762⟩,⟨(R (R Z2715 u84 84) u115 115),Z7629,(R (R Z2715 u84 84) u115 115),(R (R Z2715 u84 84) u115 115)⟩,(R Z4168 u84 84)⟩,⟨⟨(R u71 Z749 71),Z5289,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2083,(R Z5839 u48 48),Z2083,Z2083⟩,(R u57 Z2940 57),Z4504⟩,⟨⟨(R (R Z1102 u6 6) u24 24),(R (R Z5489 u48 48) u115 115),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z2276,Z6428,Z2276,Z2276⟩,(R u126 Z3301 126),(R Z4959 u48 48)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z5096 u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1606,(R Z5618 u48 48),Z1606,Z1606⟩,⟨Z2576,(R Z6872 u4 4),Z2576,Z2576⟩,Z3805⟩,⟨⟨(R u76 Z584 76),(R Z5217 u115 115),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u40 Z1819 40),Z5765,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2769,(R Z7750 u28 28),Z2769,Z2769⟩,Z4334⟩,⟨⟨(R u65 Z847 65),Z5310,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2151,(R Z5866 u115 115),Z2151,Z2151⟩,(R u62 (R u57 Z2970 57) 62),(R Z4622 u48 48)⟩,⟨⟨Z1210,(R Z5513 u93 93),Z1210,Z1210⟩,⟨Z2306,(R Z6568 u28 28),Z2306,Z2306⟩,Z3422,(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5119 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1692 65),(R Z5636 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,(R Z7217 u28 28),Z2623,Z2623⟩,Z3863⟩,⟨⟨Z609,Z5237,Z609,Z609⟩,⟨Z1868,Z5786,Z1868,Z1868⟩,⟨(R u126 Z2813 126),Z7851,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4396 u48 48) u93 93)⟩,⟨⟨(R Z913 u84 84),(R Z5436 u48 48),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2198,(R Z6020 u4 4),Z2198,Z2198⟩,(R (R Z3069 u115 115) u127 127),(R Z4700 u115 115)⟩,⟨⟨(R u121 Z1277 121),(R Z5542 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2367 62),(R Z6744 u4 4),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3522,(R Z4997 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5031 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1421 90),(R (R Z5570 u48 48) u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2449,(R (R Z6796 u4 4) u28 28),Z2449,Z2449⟩,Z3658⟩,⟨⟨(R u76 Z481 76),(R Z5157 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u102 Z1744 102),Z5676,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2681,(R (R Z7578 u24 24) u28 28),Z2681,Z2681⟩,Z4086⟩,⟨⟨Z689,Z5274,Z689,Z689⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5819 u48 48),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,Z2909,Z4458⟩,⟨⟨Z1053,Z5471,Z1053,Z1053⟩,⟨Z2245,Z6272,Z2245,Z2245⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4930 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5061 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1472 u61 61),(R Z5593 u115 115),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2507,(R (R Z6844 u4 4) u28 28),Z2507,Z2507⟩,Z3756⟩,⟨⟨Z545,(R Z5181 u84 84),Z545,Z545⟩,⟨(R (R Z1788 u3 3) u39 39),Z5705,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2719,(R (R Z7694 u24 24) u28 28),Z2719,Z2719⟩,(R Z4184 u84 84)⟩,⟨⟨(R u76 Z791 76),(R Z5294 u48 48),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u121 Z2112 121),(R (R Z5844 u48 48) u115 115),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2954 121),(R Z4564 u48 48)⟩,⟨⟨Z1114,(R Z5494 u115 115),Z1114,Z1114⟩,⟨Z2280,Z6448,Z2280,Z2280⟩,(R u126 Z3305 126),Z4963⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5100 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1651,Z5622,Z1651,Z1651⟩,⟨Z2586,(R Z6883 u4 4),Z2586,Z2586⟩,Z3828⟩,⟨⟨(R u76 Z588 76),(R Z5222 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u40 Z1829 40),(R Z5770 u48 48),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u62 Z2774 62),(R Z7763 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4344 u48 48)⟩,⟨⟨(R u65 Z854 65),(R Z5422 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2160,(R (R Z5956 u4 4) u6 6),Z2160,Z2160⟩,(R u57 Z3020 57),(R Z4650 u48 48)⟩,⟨⟨(R (R Z1229 u72 72) u84 84),(R Z5517 u93 93),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R Z2318 u61 61),Z6664,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3428,Z4983⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5123 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1700 65),Z5641,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2637,Z7292,Z2637,Z2637⟩,Z3873⟩,⟨⟨Z626,Z5241,Z626,Z626⟩,⟨Z1888,Z5793,Z1888,Z1888⟩,Z2825,(R Z4408 u93 93)⟩,⟨⟨Z954,Z5440,Z954,Z954⟩,⟨Z2210,(R (R Z6044 u6 6) u16 16),Z2210,Z2210⟩,(R (R Z3094 u28 28) u64 64),Z4724⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5547 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u126 Z2384 126),(R Z6758 u4 4),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3531,Z5012⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25284 ok25284)
