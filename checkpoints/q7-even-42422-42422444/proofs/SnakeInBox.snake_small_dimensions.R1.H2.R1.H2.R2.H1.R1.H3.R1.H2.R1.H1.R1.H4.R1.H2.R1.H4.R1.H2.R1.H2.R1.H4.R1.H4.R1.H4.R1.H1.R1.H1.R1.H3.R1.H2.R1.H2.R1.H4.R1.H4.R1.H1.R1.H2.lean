import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s34039 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 7379472334386467536924) (lf 12013838499) (lf 12013838499)) (node (lf 14295834821) (lf 954868681635692608) (lf 14295834821) (lf 14295834821)) (node (lf 135805324288199) (lf 828747003763834900) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1206988890263601156) (lf 1035913685262712860) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12550774955) (lf 7084360466799689891884) (lf 12550774955) (lf 12550774955)) (node (lf 13624713357) (lf 126451354222678) (lf 13624713357) (lf 13624713357)) (node (lf 1728691) (lf 7231871356900223533078) (lf 1728691) (lf 1728691))) (node (node (lf 12147990677) (lf 900819990092513334) (lf 12147990677) (lf 12147990677)) (node (lf 12550856883) (lf 837768492509249588) (lf 12550856883) (lf 12550856883)) (node (lf 1531270608053633044) (lf 909811792090447880) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3547567) (lf 828753601639006240) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186381) (lf 109960223391816) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107373) (lf 8265096208204882935862) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001951) (lf 7453151215494289850380) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424565) (lf 936856486981271620) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 8264961085922410414108) (lf 11611185285) (lf 11611185285)) (node (lf 98530627489893313900199942) (lf 8486457146985404858440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621357445551800392) (lf 6494001592850987663380) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1433745) (lf 900814488306286603) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 7379535393577343860780) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 1117019159479058534) (lf 5302214727) (lf 5302214727)) (node (lf 17114783975) (lf 7305793441184017317910) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671546515) (lf 1144014369366392843) (lf 10671546515) (lf 10671546515)) (node (lf 846776247694688404) (lf 9150485879449511854132) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12618104419007622332438) (lf 101166210138120) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260687) (lf 8191246169420499304480) (lf 3260687) (lf 3260687))) (node (node (lf 270367) (lf 116555749425163) (lf 270367) (lf 270367)) (node (lf 8523358239) (lf 1008906379606097974) (lf 8523358239) (lf 8523358239)) (node (lf 1008928926708908190) (lf 6051225687487578062860) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440961) (lf 8191291225207982391364) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 12282290339) (lf 8043681221830785957916) (lf 12282290339) (lf 12282290339)) (node (lf 57729259986953) (lf 9371954905720602493000) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574823) (lf 999900282278887444) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14027071633) (lf 819754097288069172) (lf 14027071633) (lf 14027071633)) (node (lf 385063) (lf 8486403088396713525292) (lf 385063) (lf 385063)) (node (lf 1712209) (lf 1044912086343319560) (lf 1712209) (lf 1712209)) (node (lf 17181671612) (lf 7305631313796454940698) (lf 17181671612) (lf 17181671612))) (node (node (lf 50031738707987) (lf 1144016568389681163) (lf 50031738707987) (lf 50031738707987)) (node (lf 1107986675685179542) (lf 9371927873127721943092) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1558297154224275482) (lf 107764488110088) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277083) (lf 891813892429758502) (lf 3277083) (lf 3277083))) (node (node (lf 35736342749213) (lf 139646433148939) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197630113) (lf 9371846811632964010042) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025113761) (lf 7305658327697637818380) (lf 123710025113761) (lf 123710025113761)) (lf 3162443))) (node (node (node (lf 145136138895364) (lf 810733703893778460) (lf 145136138895364) (lf 145136138895364)) (node (lf 15637880997) (lf 1144000075715493916) (lf 15637880997) (lf 15637880997)) (node (lf 15638012101) (lf 9150593983432754987092) (lf 15638012101) (lf 15638012101)) (node (lf 62129856913489) (lf 5903651740395191353366) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7748434236364146507923) (lf 1008905281906409524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 981879284283686956) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 693636807732150280) (lf 5839167571) (lf 5839167571)) (node (lf 17249018081) (lf 891813891624452122) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618171440365453450) (lf 105562176880704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581241) (lf 9150422830154240180278) (lf 1581241) (lf 1581241)) (node (lf 14832853205) (lf 999910174259494920) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 8560289140584953397286) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454621) (lf 1117015861950873696) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624713411) (lf 9150620990736868098106) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 8191291194421656813580) (lf 1892455) (lf 1892455)) (lf 3408215)))) (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 801734203301724323) (lf 8264916049926136627228) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1745093) (lf 1035933474257289280) (lf 1745093) (lf 1745093)) (node (lf 131407143297191) (lf 6051252713483388846100) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11610988677) (lf 1116978478555529244) (lf 11610988677) (lf 11610988677)) (node (lf 6862972516324592599178) (lf 8043591158634331406380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832771213) (lf 139646433362006) (lf 14832771213) (lf 14832771213)) (node (lf 8121147495) (lf 8560036930209727168534) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295670933) (lf 100061329932299) (lf 14295670933) (lf 14295670933)) (node (lf 12550824083) (lf 9150422829054728552500) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 747685501624123400) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 8191102054232423186464) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682637) (lf 1117002668079775816) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559197) (lf 9371900852629469298742) (lf 12953559197) (lf 12953559197)) (node (lf 69825364451415) (lf 8781316788803793485836) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408183) (lf 936857586492899398) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 1351813) (lf 7379535384781250838556) (lf 1351813) (lf 1351813)) (node (lf 127007486173379) (lf 981894675970048072) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835915977) (lf 7674593213570546450452) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695883) (lf 94567060389932) (lf 1695883) (lf 1695883)) (node (lf 103915460010125) (lf 9150422824656682041388) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 666609712007053320) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 7453376400973216923670) (lf 2039929) (lf 2039929))) (node (node (lf 10805764245) (lf 954865384644313146) (lf 10805764245) (lf 10805764245)) (node (lf 3691405335) (lf 8486457135990288580660) (lf 3691405335) (lf 3691405335)) (node (lf 16711852233) (lf 936839987327189000) (lf 16711852233) (lf 16711852233)) (node (lf 3195157) (lf 828753601907441700) (lf 3195157) (lf 3195157))) (node (node (lf 6375596059) (lf 1144030862041055243) (lf 6375596059) (lf 6375596059)) (node (lf 8523276335) (lf 1144014369366868022) (lf 8523276335) (lf 8523276335)) (node (lf 1144036915530023070) (lf 7305604284502109274124) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178821) (lf 8560289158177139441734) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 100064618266635) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 9371846795140289593372) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 9372062992111659581512) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584177088541343790) (lf 8191237155624174780436) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1543675923) (lf 864790093561856052) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 954857684774584364) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 720657306387382280) (lf 62128917192777) (lf 62128917192777)) (node (lf 141304358953199) (lf 7674593216869081333786) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 102815008792731) (lf 954868683179196480) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639157) (lf 9371954894725486215220) (lf 12416639157) (lf 12416639157)) (node (lf 122610379350171) (lf 122058139484168) (lf 122610379350171) (lf 122610379350171)) (node (lf 3440925) (lf 1044936279760633894) (lf 3440925) (lf 3440925))) (node (node (lf 1297089471455674396) (lf 1035947767908483083) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1153027620096835744) (lf 8486457139288823463994) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15101206689) (lf 8560036924712169029644) (lf 15101206689) (lf 15101206689)) (lf 3342667))) (node (node (node (lf 1138699) (lf 837755296490422283) (lf 1138699) (lf 1138699)) (node (lf 127555161342116) (lf 9371927859933582409756) (lf 127555161342116) (lf 127555161342116)) (node (lf 1486230763019452426) (lf 1117009263874408532) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 7583965233) (lf 6125039690877872898070) (lf 7583965233) (lf 7583965233))) (node (node (lf 29139004465157) (lf 98965107114036) (lf 29139004465157) (lf 29139004465157)) (node (lf 864788446912544912) (lf 9150593961442522431532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151123) (lf 792716001010696200) (lf 5839151123) (lf 5839151123)) (node (lf 3162371) (lf 7305793443383040573466) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236557) (lf 1144019867529101376) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 864791189785149494) (lf 1531963) (lf 1531963)) (node (lf 1843421) (lf 1044957166320730120) (lf 1843421) (lf 1843421)) (node (lf 3309863) (lf 7674737340853250474026) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454609) (lf 126451354222603) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 7822320312737077985344) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 8781650055176219508748) (lf 61029942616103) (lf 61029942616103)) (lf 3359067)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 1315075282931302404) (lf 8043591149838238384156) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1630279) (lf 8265123235300205346880) (lf 1630279) (lf 1630279)) (node (lf 1071984270166769830) (lf 7674566191972782178324) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 647179) (lf 810742499986800684) (lf 647179) (lf 647179)) (node (lf 24741897609229) (lf 9371756731943835041836) (lf 24741897609229) (lf 24741897609229)) (node (lf 120960239353996) (lf 9150621008329054142554) (lf 120960239353996) (lf 120960239353996)) (node (lf 8523800663) (lf 7674638250666331865110) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822230220957683957892) (lf 1008906378532012043) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 169328347856916) (lf 8043645206227906461748) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641470535) (lf 891800691847462920) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178765) (lf 882806692772347936) (lf 3178765) (lf 3178765))) (node (node (lf 8117288054694580748428) (lf 981901276059746388) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7084401006900703232156) (lf 1116992771199778870) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 105785658223678075989245982) (lf 6493929530858903093260) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440955) (lf 936859785516154954) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 30239724199971) (lf 7379562406379015110684) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035941177416278150) (lf 1117002666804428872) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2040041) (lf 7674611227969055965204) (lf 2040041) (lf 2040041))) (node (node (lf 1433759) (lf 1008900883591462956) (lf 1433759) (lf 1433759)) (node (lf 846773498580074636) (lf 864785692227010604) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966989007) (lf 747674506507681800) (lf 14966989007) (lf 14966989007)) (node (lf 25233924200) (lf 7674755344256643710998) (lf 25233924200) (lf 25233924200))) (node (node (lf 12416458901) (lf 981886979388424203) (lf 12416458901) (lf 12416458901)) (node (lf 11437512780695877238806) (lf 1035926877187522612) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843401) (lf 936842186350477320) (lf 1843401) (lf 1843401)) (node (lf 3211543) (lf 936849888569327652) (lf 3211543) (lf 3211543))) (node (node (lf 10805829787) (lf 123151745466379) (lf 10805829787) (lf 10805829787)) (node (lf 11732696719620319854622) (lf 8043645209526441345082) (lf 11732696719620319854622) (lf 11732696719620319854622)) (node (lf 193520556818464) (lf 6125039685380314759180) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211591) (lf 8781695136252470034526) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 116557292929035) (lf 1105927) (lf 1105927)) (node (lf 11879637157) (lf 8486457122796149047324) (lf 11879637157) (lf 11879637157)) (node (lf 12101532530700077006856) (lf 1117009263874195540) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040911023) (lf 8191246162823429537812) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 900818890849321012) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 954857686519414828) (lf 16040452263) (lf 16040452263)) (node (lf 12396716473473078771784) (lf 101165002031112) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1153061708850118878) (lf 7305676349792728727578) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 120409073885339) (lf 105558888153099) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515703) (lf 1116991671688364084) (lf 1515703) (lf 1515703)) (node (lf 122610245001371) (lf 909834881834975240) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 8191237165519779430438) (lf 3211553) (lf 3211553))) (node (node (lf 10805829789) (lf 1117012562409111563) (lf 10805829789) (lf 10805829789)) (node (lf 4765294659) (lf 981886979388653626) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 8191147079233580695564) (lf 6913024067) (lf 6913024067)) (lf 3342673))) (node (node (node (lf 614411) (lf 954848891969896476) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 9371954881531346681884) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 1035947767908483158) (lf 14698504387) (lf 14698504387)) (node (lf 974931) (lf 7305631311597431685142) (lf 974931) (lf 974931))) (node (node (lf 10182836931262867980292) (lf 1116991671687872523) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187619) (lf 6863008549512073887796) (lf 3557187619) (lf 3557187619)) (node (lf 14295916739) (lf 909809593067159560) (lf 14295916739) (lf 14295916739)) (node (lf 3252619) (lf 7674737332057157451802) (lf 3252619) (lf 3252619))) (node (node (lf 1279039888305635348) (lf 109960491614280) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 102816351084699) (lf 8043681236124437119030) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810589) (lf 5903624713299868942348) (lf 1810589) (lf 1810589)) (node (lf 3309867) (lf 7674728336952530599984) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 1144040758250029158) (lf 2885984291) (lf 2885984291)) (node (lf 46734143692805) (lf 8486403099391829803072) (lf 46734143692805) (lf 46734143692805)) (node (lf 61029808136231) (lf 6493929535256949604372) (lf 61029808136231) (lf 61029808136231)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 6863008536317934354460) (lf 1351843) (lf 1351843)) (node (lf 56630151028807) (lf 9150620994035402981440) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642343) (lf 6493992585651732906004) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9961593105864873558022) (lf 837764092583575563) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 3288702989) (lf 819749695953223724) (lf 3288702989) (lf 3288702989)) (node (lf 5436465227) (lf 9372063002007264231514) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 909828289865531414) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632915856606773254) (lf 100063074762763) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103915996881045) (lf 900818887292551220) (lf 103915996881045) (lf 103915996881045)) (node (lf 65427317907479) (lf 1044923081459761160) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326221) (lf 999900283084193824) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615890572) (lf 1035944471588290644) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362526767) (lf 981884781841825846) (lf 4362526767) (lf 4362526767)) (node (lf 140202833862815) (lf 7453160222693544607756) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244351) (lf 8191246189211708604484) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 8265006121918684200988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 981894677446475848) (lf 57729259987013) (lf 57729259987013)) (node (lf 1949866) (lf 7453277320681902964756) (lf 1949866) (lf 1949866))) (node (node (lf 10805715085) (lf 1116987273641295879) (lf 10805715085) (lf 10805715085)) (node (lf 401455) (lf 7822320301741961707564) (lf 401455) (lf 401455)) (node (lf 16040714443) (lf 891789696731021320) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410315186360) (lf 6051252716781923729434) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101165808402580) (lf 102262098051083) (lf 101165808402580) (lf 101165808402580)) (node (lf 828762948696850582) (lf 8265123228703135580212) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1794139) (lf 909823886718533640) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 7305703377987562766374) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 7516897291) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 8043681238323460374586) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321425) (lf 6125057699778824273932) (lf 15101321425) (lf 15101321425)) (lf 3342663))) (node (node (node (lf 581639) (lf 126452897726475) (lf 581639) (lf 581639)) (node (lf 15637815463) (lf 981870486714236956) (lf 15637815463) (lf 15637815463)) (node (lf 14027399367) (lf 9150566961834990714964) (lf 14027399367) (lf 14027399367)) (node (lf 1144045712428351662) (lf 8560199058696801173524) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12013723795) (lf 98961818288139) (lf 12013723795) (lf 12013723795)) (node (lf 1369129474381430828) (lf 1035922479141011500) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14027399313) (lf 936830091722391560) (lf 14027399313) (lf 14027399313)) (node (lf 140204243271902) (lf 8560054946807259938842) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 120409073868947) (lf 1008911878707740736) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526453) (lf 7822257256844736544822) (lf 12953526453) (lf 12953526453)) (node (lf 999920078253801626) (lf 936857579513495560) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178789) (lf 8560181054193896308774) (lf 3178789) (lf 3178789))) (node (node (lf 10805813393) (lf 1035951068658057312) (lf 10805813393) (lf 10805813393)) (node (lf 5033746499) (lf 981886980865081402) (lf 5033746499) (lf 5033746499)) (node (lf 1900708) (lf 7674737324360576057356) (lf 1900708) (lf 1900708)) (lf 3473749))) (node (node (node (lf 1663115) (lf 981870489734168604) (lf 1663115) (lf 1663115)) (node (lf 102816082665643) (lf 1144000075715706908) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698504387) (lf 1035951066443415638) (lf 14698504387) (lf 14698504387)) (node (lf 679987) (lf 828752501456273430) (lf 679987) (lf 679987))) (node (node (lf 14295408787) (lf 837769595309211702) (lf 14295408787) (lf 14295408787)) (node (lf 12282405043) (lf 8486322028001467220020) (lf 12282405043) (lf 12282405043)) (node (lf 981901281160872082) (lf 720660604922314760) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326211) (lf 8781650062872800903194) (lf 3326211) (lf 3326211))) (node (node (lf 88521223397517) (lf 1008916274136809483) (lf 88521223397517) (lf 88521223397517)) (node (lf 846779546229620890) (lf 9150485880549023481910) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825498701915) (lf 6493920523659648335884) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260721) (lf 7674755358550294872112) (lf 3260721) (lf 3260721))) (node (node (lf 3422871587) (lf 139646433361931) (lf 3422871587) (lf 3422871587)) (node (lf 13490495683) (lf 954868679890862144) (lf 13490495683) (lf 13490495683)) (node (lf 108203214782563847118569510) (lf 7674521155976508391444) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3342687))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 7822194192156302082076) (lf 11476983971) (lf 11476983971)) (node (lf 1646789) (lf 9150539929242110165056) (lf 1646789) (lf 1646789)) (node (lf 128108608413863) (lf 7305604288900155785236) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10537279629) (lf 1035913683047514123) (lf 10537279629) (lf 10537279629)) (node (lf 11745452195) (lf 7379508371979579588652) (lf 11745452195) (lf 11745452195)) (node (lf 14832722061) (lf 1117019159478976598) (lf 14832722061) (lf 14832722061)) (node (lf 16510501042) (lf 7305658333195195957270) (lf 16510501042) (lf 16510501042))) (node (node (lf 14295474325) (lf 900819990360948790) (lf 14295474325) (lf 14295474325)) (node (lf 12282388643) (lf 8043618184630142189620) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 936833390257324040) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3383707) (lf 7231871362397781671968) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230797) (lf 109958679560203) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107357) (lf 8486457137089800208438) (lf 12685107357) (lf 12685107357)) (node (lf 69825498701903) (lf 7674512144379207122956) (lf 69825498701903) (lf 69825498701903)) (node (lf 3506485) (lf 999906881764573252) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204363) (lf 3539315) (lf 1204363) (lf 1204363)) (node (lf 1417381) (lf 8486322014807327686684) (lf 1417381) (lf 1417381)) (node (lf 98531217785703672605851654) (lf 954873079682203720) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016103) (lf 828753600833699860) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695889) (lf 954857684640038919) (lf 1695889) (lf 1695889)) (node (lf 103915460059277) (lf 7822257251347178405932) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989323) (lf 1144040757645934694) (lf 6375989323) (lf 6375989323)) (node (lf 17114783927) (lf 7674728322658879438870) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282159251) (lf 864793387331960843) (lf 12282159251) (lf 12282159251)) (node (lf 846777897163456660) (lf 9371846808334429126708) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 15101239497) (lf 882796790993436680) (lf 15101239497) (lf 15101239497)) (node (lf 3293455) (lf 8560181050895361425440) (lf 3293455) (lf 3293455))) (node (node (lf 6375612447) (lf 1117009264881107028) (lf 6375612447) (lf 6375612447)) (node (lf 3959873583) (lf 1035927977370370102) (lf 3959873583) (lf 3959873583)) (node (lf 1144037465621479582) (lf 6125012663782550487052) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3506497) (lf 8560226106682844512324) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 8486403079600620503068) (lf 15503515811) (lf 15503515811)) (node (lf 57729796874309) (lf 1035937872975020104) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856897071) (lf 1044936278552674324) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14027202705) (lf 819754091852234763) (lf 14027202705) (lf 14027202705)) (node (lf 7449468967) (lf 900814490990870572) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412361) (lf 1071933684510195720) (lf 53331750412361) (lf 53331750412361)) (node (lf 2089087) (lf 7305649328194964455450) (lf 2089087) (lf 2089087))) (node (node (lf 85231410240267290920763402) (lf 900825487650652224) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107986125593821334) (lf 8486511179185817124916) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558297154224209946) (lf 108863999754248) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326235) (lf 909828290939273254) (lf 3326235) (lf 3326235))) (node (node (lf 53330676293663) (lf 1008926172358901850) (lf 53330676293663) (lf 53330676293663)) (node (lf 869298094524989600) (lf 954865381355978810) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15101305041) (lf 7453232280287582666764) (lf 15101305041) (lf 15101305041)) (lf 3195211))) (node (node (node (lf 1188989884648439812) (lf 810733698323546123) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15637881009) (lf 8265123215508996046876) (lf 15637881009) (lf 15637881009)) (node (lf 15638077641) (lf 9371954912317672259668) (lf 15638077641) (lf 15638077641)) (node (lf 62129856913457) (lf 828747003898052630) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220629) (lf 1035926879402246196) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 9150566939844758159404) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 720658405899026440) (lf 6107603027) (lf 6107603027)) (node (lf 17249018049) (lf 909828290133966874) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043618172539877081226) (lf 105560632983563) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 9371783759039157452854) (lf 16711688377) (lf 16711688377)) (node (lf 1810651) (lf 1044946171204288520) (lf 1810651) (lf 1810651)) (node (lf 3211559) (lf 8781650069469870669862) (lf 3211559) (lf 3211559))) (node (node (lf 12953329809) (lf 1117015860944044043) (lf 12953329809) (lf 12953329809)) (node (lf 14161584323) (lf 1116994970223247418) (lf 14161584323) (lf 14161584323)) (node (lf 57731273482311) (lf 8560226075896518934540) (lf 57731273482311) (lf 57731273482311)) (lf 3424599)))) (node (node (node (node (lf 286731) (lf 3228009) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 8486276978811053899804) (lf 1351717) (lf 1351717)) (node (lf 14295801989) (lf 105560633163840) (lf 14295801989) (lf 14295801989)) (node (lf 135805189808295) (lf 6125039689778361270292) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11611119757) (lf 1116978477548142603) (lf 11611119757) (lf 11611119757)) (node (lf 1417261) (lf 8264952087519248678956) (lf 1417261) (lf 1417261)) (node (lf 14832672909) (lf 1008926170815397978) (lf 14832672909) (lf 14832672909)) (node (lf 8121147479) (lf 7305676347593705472022) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626117) (lf 981884783385329718) (lf 99516339626117) (lf 99516339626117)) (node (lf 6863008549520194945170) (lf 7379562419573154644020) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832804037) (lf 792721498568917000) (lf 14832804037) (lf 14832804037)) (node (lf 3260681) (lf 8560036935707285307424) (lf 3260681) (lf 3260681))) (node (node (lf 103914386137229) (lf 1144024265575612488) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 1008906378532274230) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938719) (lf 5682272791614206427148) (lf 52232909938719) (lf 52232909938719)) (node (lf 3522871) (lf 999907981276201030) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 12148121765) (lf 8043618171436002656284) (lf 12148121765) (lf 12148121765)) (node (lf 927851487757353094) (lf 1008916274136924232) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16712016103) (lf 8191102047635353419796) (lf 16712016103) (lf 16712016103))) (node (node (lf 1302663) (lf 94563771711499) (lf 1302663) (lf 1302663)) (node (lf 846773498580123812) (lf 9371783753541599313964) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449862223) (lf 675616911396012040) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161192) (lf 7674737329858134196246) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1237141) (lf 954865381221548043) (lf 1237141) (lf 1237141)) (node (lf 30239992635415) (lf 954862084565925940) (lf 30239992635415) (lf 30239992635415)) (node (lf 1745097) (lf 999890383049900040) (lf 1745097) (lf 1745097)) (node (lf 3227925) (lf 7305658340891777351716) (lf 3227925) (lf 3227925))) (node (node (lf 253975) (lf 119855827861590) (lf 253975) (lf 253975)) (node (lf 8523276319) (lf 7379562422871689527354) (lf 8523276319) (lf 8523276319)) (node (lf 1843297) (lf 7453178237092054122508) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 8781650087062056714310) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 102263641554955) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 954848888681562140) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101532530700077023300) (lf 981901273039814740) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 110621361578709332299202606) (lf 8560172037099036901396) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1812111379) (lf 864790088797028363) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 8043735273822407524396) (lf 16040468655) (lf 16040468655)) (node (lf 1513262256791076936) (lf 738671705165299720) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 141304358953183) (lf 8191102050933888303130) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 120407194837147) (lf 954868679756480523) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526455) (lf 1035926877858742324) (lf 12953526455) (lf 12953526455)) (node (lf 121510733373595) (lf 127555697704968) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490077) (lf 1071957877524906022) (lf 3490077) (lf 3490077))) (node (node (lf 10625756967207516225564) (lf 119854284357643) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1153027619828400288) (lf 954865383100809274) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 17248821409) (lf 7305676342096147333132) (lf 17248821409) (lf 17248821409)) (lf 3178833))) (node (node (node (lf 106507) (lf 864776894657298443) (lf 106507) (lf 106507)) (node (lf 127555698213028) (lf 8486511165991677591580) (lf 127555698213028) (lf 127555698213028)) (node (lf 12175256455500754599946) (lf 1144030862041284692) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129454063665) (lf 6493974572352735019030) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46731190509573) (lf 98963563118603) (lf 46731190509573) (lf 46731190509573)) (node (lf 1466419) (lf 9150620983040286703660) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 101165136265224) (lf 6107586627) (lf 6107586627)) (node (lf 3187075) (lf 7674728324857902694426) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 1144019866924613643) (lf 15944730714125) (lf 15944730714125)) (node (lf 3959775259) (lf 8043645207327418089526) (lf 3959775259) (lf 3959775259)) (node (lf 15101304989) (lf 1071978764487606280) (lf 15101304989) (lf 15101304989)) (node (lf 3162411) (lf 882806693846089776) (lf 3162411) (lf 3162411))) (node (node (lf 8265006124671624773776) (lf 1117019160485757030) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 945866985711370435) (lf 900825484362317888) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 57731273252903) (lf 5903633724897170210836) (lf 57731273252903) (lf 57731273252903)) (lf 3391835)))) (node (node (node (node (lf 548899) (lf 3309935) (lf 548899) (lf 548899)) (node (lf 1315079680977813508) (lf 8264952078723155656732) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 47833655337027) (lf 8486484164185122619456) (lf 47833655337027) (lf 47833655337027)) (node (lf 1108013067185733798) (lf 8191075026037589147668) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 385055) (lf 810742494416699403) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 6863008545114027376684) (lf 3020251173) (lf 3020251173)) (node (lf 120959836651660) (lf 9371981937213971415130) (lf 120959836651660) (lf 120959836651660)) (node (lf 8523800631) (lf 8560081966206000955414) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 1035927978913873974) (lf 1237015) (lf 1237015)) (node (lf 1387137825643986964) (lf 8265006135112823734324) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641470487) (lf 909815090625380360) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195149) (lf 891813892027105312) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939732) (lf 981901273039798283) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362559543) (lf 1144014369366655030) (lf 4362559543) (lf 4362559543)) (node (lf 123710025195727) (lf 828744804203675660) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506491) (lf 999913478834339920) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 56628540137507) (lf 7822284264148849655836) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035941177349128326) (lf 1144024264971305032) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908937) (lf 8191120062033862934548) (lf 1908937) (lf 1908937))) (node (node (lf 1695903) (lf 1008900880973791243) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 8043645201829859950636) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 765688905285599240) (lf 16040730831) (lf 16040730831)) (node (lf 17249018103) (lf 8560226081394077073430) (lf 17249018103) (lf 17249018103))) (node (node (lf 1319061) (lf 1008908580172857402) (lf 1319061) (lf 1319061)) (node (lf 101717107957927) (lf 98963563397172) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040033) (lf 101166881308680) (lf 2040033) (lf 2040033)) (node (lf 3227927) (lf 8560226089090658467876) (lf 3227927) (lf 3227927))) (node (node (lf 10805829783) (lf 126452897726550) (lf 10805829783) (lf 10805829783)) (node (lf 11732696716321784971294) (lf 9150449853951027707962) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 193520556703776) (lf 828750301761896460) (lf 193520556703776) (lf 193520556703776)) (lf 3227975))) (node (node (node (lf 73735) (lf 9060401163) (lf 73735) (lf 73735)) (node (lf 12416508069) (lf 954848890426392604) (lf 12416508069) (lf 12416508069)) (node (lf 114912455614661) (lf 8265123246295321624660) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718415) (lf 8560181044298291658772) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013707411) (lf 954862086109429812) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 9150539918246993887276) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 882786895388639240) (lf 14027448521) (lf 14027448521)) (node (lf 140754603131118) (lf 7453250302382673575962) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 102815008776339) (lf 105562445103168) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622839) (lf 1144013269855240244) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 936856480001851400) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 7453376409769309945894) (lf 3244321) (lf 3244321))) (node (node (lf 123705863954589) (lf 1144034161180262490) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033730115) (lf 1035930175722405946) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 891813890684928012) (lf 6913024035) (lf 6913024035)) (lf 3375445))) (node (node (node (lf 1155211) (lf 954848888546885643) (lf 1155211) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 1035913683719208988) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663171) (lf 119854284357718) (lf 1663171) (lf 1663171)) (node (lf 974899) (lf 7674566193072293806102) (lf 974899) (lf 974899))) (node (node (lf 10182981046450943836164) (lf 1116991672963498036) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3557187603) (lf 7379517383576880857140) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 936831191234035720) (lf 14295916691) (lf 14295916691)) (node (lf 3260675) (lf 8191246166121964421146) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305635340) (lf 981894678989979720) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 103366643826858) (lf 8265042165009354391606) (lf 103366643826858) (lf 103366643826858)) (node (lf 1826911) (lf 6051198665889813790732) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 8191237171017337569328) (lf 3178801) (lf 3178801))) (node (node (lf 3422855203) (lf 1144040757645852683) (lf 3422855203) (lf 3422855203)) (node (lf 11953868501719538221060) (lf 900825486107148352) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214782563847118798918) (lf 828744804740546580) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211615)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 7379517370382741323804) (lf 11611185315) (lf 11611185315)) (node (lf 56630687899719) (lf 1116998268758130752) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 7305649324896429572116) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187979) (lf 864785695515344940) (lf 1187979) (lf 1187979)) (node (lf 103915728511147) (lf 8043600165833586163756) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465223) (lf 9150621011627589025888) (lf 5436465223) (lf 5436465223)) (node (lf 17114800375) (lf 936849887629803542) (lf 17114800375) (lf 17114800375))) (node (node (lf 10256777031044682629126) (lf 1116992772206690358) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 846777897163571364) (lf 8043681235024925491252) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 65426780905495) (lf 792723697592205320) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 7305793446681575456800) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 1035944469373550603) (lf 1302559) (lf 1302559)) (node (lf 4362526751) (lf 9150566945342316298294) (lf 4362526751) (lf 4362526751)) (node (lf 140202699612367) (lf 7674521151578461880332) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277119) (lf 8560181070686570725444) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 9150449837458353291292) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 9150566955237920948296) (lf 40136939708425) (lf 40136939708425)) (node (lf 1654954) (lf 7674638249566820237332) (lf 1654954) (lf 1654954))) (node (node (lf 11879456909) (lf 1116987274648551468) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 900814489246040108) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 909804095508938760) (lf 14966972615) (lf 14966972615)) (node (lf 2105565) (lf 6125039693076896153626) (lf 2105565) (lf 2105565))) (node (node (lf 1269787) (lf 1116994971229945914) (lf 1269787) (lf 1269787)) (node (lf 1107986675685277862) (lf 8486484157588052852788) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 52232909905995) (lf 936845484885409800) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162395) (lf 8191147093527231856678) (lf 3162395) (lf 3162395))) (node (node (lf 14966579351) (lf 136348502523990) (lf 14966579351) (lf 14966579351)) (node (lf 106115557171377) (lf 8265042167208377647162) (lf 106115557171377) (lf 106115557171377)) (node (lf 17248821471) (lf 7674584201973245181964) (lf 17248821471) (lf 17248821471)) (lf 3408201))) (node (node (node (lf 1237127) (lf 9060614155) (lf 1237127) (lf 1237127)) (node (lf 15637880999) (lf 1035913683047989276) (lf 15637880999) (lf 15637880999)) (node (lf 128107132035271) (lf 9371927890719907987540) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584211049) (lf 8191291198819703324692) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161207443) (lf 981883683873701940) (lf 14161207443) (lf 14161207443)) (node (lf 1369155862660497452) (lf 1116987273641639980) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 15101206673) (lf 999880487445102600) (lf 15101206673) (lf 15101206673)) (node (lf 17249067257) (lf 828759098794573850) (lf 17249067257) (lf 17249067257))) (node (node (lf 6862900449933387776138) (lf 1008911876090232843) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136902151184565) (lf 837769592020877366) (lf 136902151184565) (lf 136902151184565)) (node (lf 990912328639266970) (lf 999907975236206600) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195173) (lf 7674755353052736733222) (lf 3195173) (lf 3195173))) (node (node (lf 12953329821) (lf 1035951066443415563) (lf 12953329821) (lf 12953329821)) (node (lf 5570617411) (lf 9150566947541339553850) (lf 5570617411) (lf 5570617411)) (node (lf 15570862244) (lf 8191246158425383026700) (lf 15570862244) (lf 15570862244)) (lf 3490133))) (node (node (node (lf 1155085) (lf 981870486713761803) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 9372062967922403770396) (lf 11745468587) (lf 11745468587)) (node (lf 14027415749) (lf 123152819290198) (lf 14027415749) (lf 14027415749)) (node (lf 1666396739890462770) (lf 7305649325995941199894) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516339626131) (lf 837769590141796363) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550840499) (lf 819754095744565300) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 101165404733448) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 6125057710773940551712) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 1035937874518523976) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816283967642) (lf 9371846809433940754486) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690034719) (lf 828743704692031500) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309873) (lf 8191291214212866113584) (lf 3309873) (lf 3309873))) (node (node (lf 6644097059) (lf 1144050653854679160) (lf 6644097059) (lf 6644097059)) (node (lf 14295802051) (lf 8043735284817523802176) (lf 14295802051) (lf 14295802051)) (node (lf 135805726957799) (lf 8559964871516177481748) (lf 135805726957799) (lf 135805726957799)) (lf 3375457))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 774704903586414620) (lf 12013854883) (lf 12013854883)) (node (lf 14295834821) (lf 9371900858127027437632) (lf 14295834821) (lf 14295834821)) (node (lf 135805726941383) (lf 7674539170375017906196) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11611021453) (lf 85770967580700) (lf 11611021453) (lf 11611021453)) (node (lf 12550791339) (lf 7822230229749414133804) (lf 12550791339) (lf 12550791339)) (node (lf 14832771269) (lf 1144040757645852758) (lf 14832771269) (lf 14832771269)) (node (lf 2023543) (lf 7674593214670058078230) (lf 2023543) (lf 2023543))) (node (node (lf 12147925125) (lf 954863185621057590) (lf 12147925125) (lf 12147925125)) (node (lf 12282388627) (lf 8264979113515059462196) (lf 12282388627) (lf 12282388627)) (node (lf 186922681532436) (lf 1044919782924828680) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178761) (lf 7305658338692754096160) (lf 3178761) (lf 3178761))) (node (node (lf 88521223348365) (lf 109960491827272) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559221) (lf 954863184077553718) (lf 12953559221) (lf 12953559221)) (node (lf 69825498701855) (lf 8191020978444014092300) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522869) (lf 1044942878038360132) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 819740901605031964) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768226848774) (lf 9150539933640156676168) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257865) (lf 7231871355800711905300) (lf 15638257865) (lf 15638257865))) (node (node (lf 1302667) (lf 954857688062918700) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 8043618180232095678508) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 9372063008604333998182) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 8191237156723686408214) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282224791) (lf 900822189115768890) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 954862082821095476) (lf 1499191) (lf 1499191)) (node (lf 16711950549) (lf 891803990382395400) (lf 16711950549) (lf 16711950549)) (node (lf 3326223) (lf 7674755349754201849888) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 1117009263874179083) (lf 2080595991) (lf 2080595991)) (node (lf 8523309111) (lf 9150620988537844842550) (lf 8523309111) (lf 8523309111)) (node (lf 9371954918371161129118) (lf 6272586616372495335436) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522881) (lf 8560289157077627813956) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 85770966892555) (lf 10000375941) (lf 10000375941)) (node (lf 12282355879) (lf 900805694897848348) (lf 12282355879) (lf 12282355879)) (node (lf 44535120437257) (lf 1117002666804641864) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574799) (lf 7305793440084505690132) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 936845490254913676) (lf 837768495797583924) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 909359) (lf 9150485875051465343020) (lf 909359) (lf 909359)) (node (lf 62127843434569) (lf 675621309442588680) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735135) (lf 828753601236353050) (lf 8523735135) (lf 8523735135))) (node (node (lf 85232590831888008332066826) (lf 900825483422728203) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719541) (lf 1008905280094470196) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558295504352788506) (lf 111063023042568) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375389) (lf 936849888703545382) (lf 3375389) (lf 3375389))) (node (node (lf 53330676293661) (lf 1008926169741606923) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620096901296) (lf 8043735281518988918842) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 123709890896033) (lf 7674593209172499939340) (lf 123709890896033) (lf 123709890896033)) (lf 3244363))) (node (node (node (lf 1188989884648439812) (lf 819740903148535836) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101166882275492) (lf 981870488190664732) (lf 101166882275492) (lf 101166882275492)) (node (lf 1044949476249747652) (lf 1035944470044786772) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129856716849) (lf 7231817313704694988822) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29139004465171) (lf 1035926877187244043) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686289) (lf 9371927868729675431980) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 738672804676943880) (lf 6107619411) (lf 6107619411)) (node (lf 17248821441) (lf 936849887898239002) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 1116998269764829248) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 7379562420672666271798) (lf 16711688377) (lf 16711688377)) (node (lf 14832853149) (lf 999913472794427400) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 909828291207708714) (lf 3227943) (lf 3227943))) (node (node (lf 15100813457) (lf 1144037459715145824) (lf 15100813457) (lf 15100813457)) (node (lf 13624729795) (lf 1144016568390123578) (lf 13624729795) (lf 13624729795)) (node (lf 57731273482279) (lf 8781587004781436207116) (lf 57731273482279) (lf 57731273482279)) (lf 3473751)))) (node (node (node (node (lf 548875) (lf 3162479) (lf 548875) (lf 548875)) (node (lf 29140078338083) (lf 9150359765465805717532) (lf 29140078338083) (lf 29140078338083)) (node (lf 1613957) (lf 1116998268757917760) (lf 1613957) (lf 1613957)) (node (lf 1108016365787996358) (lf 828750302298767380) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 6346382602072256233604) (lf 1144000076319801372) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 8486313016404165951532) (lf 26941055131685) (lf 26941055131685)) (node (lf 120960239354052) (lf 9150593986731289870426) (lf 120960239354052) (lf 120960239354052)) (node (lf 8121147447) (lf 7231916392896497319958) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670533) (lf 981884780365135883) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 7822284277342989189172) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 101165807435784) (lf 14295802005) (lf 14295802005)) (node (lf 3293449) (lf 7305703374689027883040) (lf 3293449) (lf 3293449))) (node (node (lf 121506572181645) (lf 116557292945492) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058205) (lf 1035927976699150390) (lf 12685058205) (lf 12685058205)) (node (lf 105784551419033653416149022) (lf 5903633720499123699724) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359035) (lf 1044943977549987910) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 8264979100320919928860) (lf 11611185285) (lf 11611185285)) (node (lf 8486430125394151096454) (lf 1035937872303800392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 8560036929110215540756) (lf 15638257865) (lf 15638257865))) (node (node (lf 1433735) (lf 981879282806915083) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 7379562415175108132908) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 693631310173929480) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161192) (lf 8191246163922941165590) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1319063) (lf 102263641784378) (lf 1319063) (lf 1319063)) (node (lf 3691307031) (lf 9371900851529957670964) (lf 3691307031) (lf 3691307031)) (node (lf 2040021) (lf 1044926379994693640) (lf 2040021) (lf 2040021)) (node (lf 3277077) (lf 7674638258362913259556) (lf 3277077) (lf 3277077))) (node (node (lf 6375596055) (lf 119852807929867) (lf 6375596055) (lf 6375596055)) (node (lf 11732417493144888000542) (lf 7822284280641524072506) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 53332689952801) (lf 8191048000041778364428) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227973) (lf 8560226109981379395658) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 105562176487435) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 8043735265026314502172) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532526851584983048) (lf 1035944469373567060) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 17114718439) (lf 7453376399873705295892) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 900818890580885556) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 8265096202707324796972) (lf 11745452199) (lf 11745452199)) (node (lf 1513271052884099144) (lf 747678904554258440) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 141304358887647) (lf 6494019610548032061466) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 102814874558611) (lf 954868683447631936) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526455) (lf 9150620987438333214772) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066955) (lf 130854232637448) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522845) (lf 7305793449980110340134) (lf 3522845) (lf 3522845))) (node (node (lf 1297089473536073758) (lf 119856096477274) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 9445602263833815416992) (lf 9150539925943575281722) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345375905) (lf 828759097855049740) (lf 141302345375905) (lf 141302345375905)) (lf 3244369))) (node (node (node (lf 221195) (lf 900805696441352220) (lf 221195) (lf 221195)) (node (lf 127555698294950) (lf 1008892085954936860) (lf 127555698294950) (lf 127555698294950)) (node (lf 14698537163) (lf 9372062998708729348180) (lf 14698537163) (lf 14698537163)) (node (lf 13577312605488242360368) (lf 828750302432985110) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 46732801187861) (lf 98965375549492) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 1116987273641852972) (lf 3691421747) (lf 3691421747)) (node (lf 6107586579) (lf 882787994900283400) (lf 6107586579) (lf 6107586579)) (node (lf 3195139) (lf 8560172040397571784730) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 954873081225707592) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414162721943142426) (lf 7822320307239519846454) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1810645) (lf 5534689831825006821388) (lf 1810645) (lf 1810645)) (node (lf 3195179) (lf 891813893100847152) (lf 3195179) (lf 3195179))) (node (node (lf 1335331) (lf 1117019159478976523) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 8043681241621995257920) (lf 1613893) (lf 1613893)) (node (lf 61029808365639) (lf 6051207677487115059220) (lf 61029808365639) (lf 61029808365639)) (lf 3440987)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 810733702350274588) (lf 11611185315) (lf 11611185315)) (node (lf 56629748359235) (lf 981890279399964736) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108016365720617126) (lf 8560009907512451268628) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 647199) (lf 819749699241558060) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 7379517379178834346028) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960239304844) (lf 1117012562409291866) (lf 120960239304844) (lf 120960239304844)) (node (lf 7986798679) (lf 882806692101259286) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832446984211) (lf 1035927976698888203) (lf 47832446984211) (lf 47832446984211)) (node (lf 169328347742228) (lf 864790092018352180) (lf 169328347742228) (lf 169328347742228)) (node (lf 47834326425623) (lf 936836688792256520) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244301) (lf 909828290536620064) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939724) (lf 1008922873824018516) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362559535) (lf 8265123229802647207990) (lf 4362559535) (lf 4362559535)) (node (lf 140202833862875) (lf 7231799293808627335180) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522875) (lf 1044949475108126800) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 864776896133988380) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 8265123239698251857992) (lf 1646665) (lf 1646665)) (node (lf 16040681643) (lf 7231916391796985692180) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695919) (lf 1035922479140667403) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 9150449846254446313516) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 792710503452475400) (lf 13893198023) (lf 13893198023)) (node (lf 17249018089) (lf 8560289131788860375062) (lf 17249018089) (lf 17249018089))) (node (node (lf 1515669) (lf 1035930177937129530) (lf 1515669) (lf 1515669)) (node (lf 101717107859607) (lf 1116991671688151092) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040009) (lf 882802288551657480) (lf 2040009) (lf 2040009)) (node (lf 3277079) (lf 828755801064947750) (lf 3277079) (lf 3277079))) (node (node (lf 14966595743) (lf 126450683002891) (lf 14966595743) (lf 14966595743)) (node (lf 1581121) (lf 7822320309438543102010) (lf 1581121) (lf 1581121)) (node (lf 15101321437) (lf 7305631306099873546252) (lf 15101321437) (lf 15101321437)) (lf 3260743))) (node (node (node (lf 188423) (lf 119855827861515) (lf 188423) (lf 188423)) (node (lf 15637733541) (lf 9150539909450900865052) (lf 15637733541) (lf 15637733541)) (node (lf 13490512069) (lf 8486484175180238897236) (lf 13490512069) (lf 13490512069)) (node (lf 17114718383) (lf 7674755343157132083220) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161191059) (lf 954862082686615563) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446959) (lf 9371900847131911159852) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101206735) (lf 891794094777597960) (lf 15101206735) (lf 15101206735)) (node (lf 140754603131102) (lf 7674611231267590848538) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 120407194820755) (lf 981890280943468608) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622839) (lf 9372062981116543303732) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867210) (lf 999906875724562440) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277089) (lf 7674737338654227218470) (lf 3277089) (lf 3277089))) (node (node (lf 12953329823) (lf 1144034160575987723) (lf 12953329823) (lf 12953329823)) (node (lf 5570601027) (lf 1116994970223034426) (lf 5570601027) (lf 5570601027)) (node (lf 15637979301) (lf 909828289194442764) (lf 15637979301) (lf 15637979301)) (lf 3391829))) (node (node (node (lf 1269899) (lf 85770967367708) (lf 1269899) (lf 1269899)) (node (lf 10994466657705893576714) (lf 9150620974244193681436) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1794251) (lf 1117012562409111638) (lf 1794251) (lf 1794251)) (node (lf 811091) (lf 8191075027137100775446) (lf 811091) (lf 811091))) (node (node (lf 10537312403) (lf 1144013270459334708) (lf 10537312403) (lf 10537312403)) (node (lf 3959873587) (lf 8043600170231632674868) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 999881586956746760) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 8191291202118238208026) (lf 3293443) (lf 3293443))) (node (node (lf 1279038238836817932) (lf 981894675969933323) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103366643826842) (lf 8486403093894271664182) (lf 103366643826842) (lf 103366643826842)) (node (lf 53332690034775) (lf 6124985642184786214924) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211569) (lf 7674737344151785357360) (lf 3211569) (lf 3211569))) (node (node (lf 6644080675) (lf 136348502524016) (lf 6644080675) (lf 6644080675)) (node (lf 1459205866317692932) (lf 9150485886046581620800) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 108203214782563847118798886) (lf 7231799298206673846292) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 7822239228152575868956) (lf 12148056227) (lf 12148056227)) (node (lf 56630687883331) (lf 954873077937373256) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755017) (lf 7674584206371291693076) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187975) (lf 864785690750451723) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 9150404810258172526636) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 9371981940512506298464) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 999900282413105174) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256777044239291965446) (lf 1116992771199516683) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 846777897163571348) (lf 8486403092794760036404) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12618104422856248672326) (lf 101166075904008) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211535) (lf 7674728328156437577760) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 116555749425159) (lf 2214846491) (lf 2214846491)) (node (lf 8523358263) (lf 9371927874227233570870) (lf 8523358263) (lf 8523358263)) (node (lf 140202699612319) (lf 8191029985643268849676) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309887) (lf 7674755369545411149892) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 7822320292945868685340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 9371927884122838220872) (lf 57729796874311) (lf 57729796874311)) (node (lf 925741) (lf 891813891221798932) (lf 925741) (lf 925741))) (node (node (lf 14026940557) (lf 1116987273641295883) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 8043681230626878980140) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 936825693675814920) (lf 16040714439) (lf 16040714439)) (node (lf 2105533) (lf 6272613645666841002010) (lf 2105533) (lf 2105533))) (node (node (lf 50031738724379) (lf 1116994970222805003) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107986675685277846) (lf 981883682330198068) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 52232909840411) (lf 999895880608120840) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 8781442903887011250214) (lf 3195163) (lf 3195163))) (node (node (lf 999887088878043286) (lf 136347495612427) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 106115557105825) (lf 900822187572265018) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321377) (lf 828753600296828940) (lf 15101321377) (lf 15101321377)) (lf 3457353))) (node (node (node (lf 1368199) (lf 136348502523915) (lf 1368199) (lf 1368199)) (node (lf 12416589989) (lf 85769423863836) (lf 12416589989) (lf 12416589989)) (node (lf 15638012103) (lf 8486511196778003169364) (lf 15638012103) (lf 15638012103)) (node (lf 7584211025) (lf 8560226080294565445652) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013756563) (lf 981883680853491723) (lf 12013756563) (lf 12013756563)) (node (lf 1369155863667154990) (lf 8265123224305089069100) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1008921229322158224) (lf 1044916484389896200) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249067233) (lf 8191147086930162090010) (lf 17249067233) (lf 17249067233))) (node (node (lf 8043492070650799079562) (lf 1035933476472012864) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515701) (lf 8043618185729653817398) (lf 1515701) (lf 1515701)) (node (lf 999919527894007962) (lf 1044943972181000200) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227941) (lf 8191291208715307974694) (lf 3227941) (lf 3227941))) (node (node (lf 15100813469) (lf 123154362925152) (lf 15100813469) (lf 15100813469)) (node (lf 6644359235) (lf 1008908578629353530) (lf 6644359235) (lf 6644359235)) (node (lf 1605796) (lf 8560181039900245147660) (lf 1605796) (lf 1605796)) (lf 3539285))) (node (node (node (lf 9887652997285959254020) (lf 1008892087498440732) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 102815948431523) (lf 6715425585324827770924) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027415693) (lf 1117015860944044118) (lf 14027415693) (lf 14027415693)) (node (lf 2023635) (lf 7674584207470803320854) (lf 2023635) (lf 2023635))) (node (node (lf 117108525670547) (lf 864791193073483830) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 9371765743541136310324) (lf 12148170915) (lf 12148170915)) (node (lf 186922681647172) (lf 882790193923571720) (lf 186922681647172) (lf 186922681647172)) (node (lf 3482023) (lf 7674584212968361459744) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186389) (lf 1035937872303685643) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559227) (lf 954863182332723254) (lf 12953559227) (lf 12953559227)) (node (lf 53332690001999) (lf 7231790286609372577804) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375413) (lf 8560226095687728234544) (lf 3375413) (lf 3375413))) (node (node (lf 11208532131) (lf 1144050653250650123) (lf 11208532131) (lf 11208532131)) (node (lf 1614019) (lf 8265096213702441074752) (lf 1614019) (lf 1614019)) (node (lf 131407277777095) (lf 6051225691885624573972) (lf 131407277777095) (lf 131407277777095)) (lf 3408225))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 8043555121041219354652) (lf 12013887651) (lf 12013887651)) (node (lf 13490495621) (lf 981890277923536960) (lf 13490495621) (lf 13490495621)) (node (lf 135805726941351) (lf 8191048004439824875540) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10537246853) (lf 85769423388683) (lf 10537246853) (lf 10537246853)) (node (lf 12550758563) (lf 810742496698466348) (lf 12550758563) (lf 12550758563)) (node (lf 14027366541) (lf 136347495825494) (lf 14027366541) (lf 14027366541)) (node (lf 8523817079) (lf 8191102048734865047574) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295408773) (lf 100064618528822) (lf 14295408773) (lf 14295408773)) (node (lf 12550824099) (lf 837768494254080052) (lf 12550824099) (lf 12550824099)) (node (lf 14295916741) (lf 738678302235164680) (lf 14295916741) (lf 14295916741)) (node (lf 3211529) (lf 7674593220167616217120) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638221) (lf 1117002667811340360) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559213) (lf 9150539923744552026166) (lf 12953559213) (lf 12953559213)) (node (lf 52232909938767) (lf 8559955859918876213260) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359031) (lf 909835988728627270) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 1482917) (lf 9150404801462079504412) (lf 1482917) (lf 1482917)) (node (lf 98531217821735768159698950) (lf 9371900862525073948744) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908967) (lf 7305658332095684329492) (lf 1908967) (lf 1908967))) (node (node (lf 1433739) (lf 954857684640038923) (lf 1433739) (lf 1433739)) (node (lf 103915728511117) (lf 8264979109117012951084) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 1144050653250650224) (lf 6375989319) (lf 6375989319)) (node (lf 1144050661371723958) (lf 8560172038198548529174) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 819742003734659206) (lf 900822184887795723) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691405351) (lf 8265096207105371308084) (lf 3691405351) (lf 3691405351)) (node (lf 1843413) (lf 909818389160312840) (lf 1843413) (lf 1843413)) (node (lf 3178773) (lf 8560226086891635212320) (lf 3178773) (lf 3178773))) (node (node (lf 253979) (lf 1144030862645379156) (lf 253979) (lf 253979)) (node (lf 8523309103) (lf 1116992771199991862) (lf 8523309103) (lf 8523309103)) (node (lf 1144037465621381278) (lf 828747003226963980) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3547567) (lf 8560226107782356140102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 98965106622475) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 9150485866255372320796) (lf 15503581351) (lf 15503581351)) (node (lf 57729259970569) (lf 1144024264971518024) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503521126143398363182) (lf 7674728321559367811092) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1204243) (lf 837768490630152203) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 9371846803936382615596) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192783) (lf 693635708220506120) (lf 62128917192783) (lf 62128917192783)) (node (lf 1720444884563640414) (lf 7305658335394219212826) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85232590957989897410068490) (lf 900825487919087680) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639157) (lf 9150593965840568942644) (lf 12416639157) (lf 12416639157)) (node (lf 12765570287405265141786) (lf 114361557975048) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391773) (lf 999900283486847014) (lf 3391773) (lf 3391773))) (node (node (lf 1297071879269629980) (lf 1035947770123173978) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1153027620096901280) (lf 8265096210403906191418) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 17248821457) (lf 8191102043237306908684) (lf 17248821457) (lf 17248821457)) (lf 3260747))) (node (node (node (lf 145140366778374) (lf 819740897712504843) (lf 145140366778374) (lf 145140366778374)) (node (lf 1044936280432230564) (lf 9150566931048665137180) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1663051) (lf 9150621005030519259220) (lf 1663051) (lf 1663051)) (node (lf 7584161873) (lf 7305604289999667413014) (lf 7584161873) (lf 7584161873))) (node (node (lf 46732801122323) (lf 98963563118599) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460881) (lf 8486511174787770613804) (lf 12953460881) (lf 12953460881)) (node (lf 5839151171) (lf 747680004065902600) (lf 5839151171) (lf 5839151171)) (node (lf 1157564758855778496) (lf 999900282681540634) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 18143888236565) (lf 1116998268757737483) (lf 18143888236565) (lf 18143888236565)) (node (lf 2039993) (lf 7822284278442500816950) (lf 2039993) (lf 2039993)) (node (lf 15101305045) (lf 1044949469739221000) (lf 15101305045) (lf 15101305045)) (node (lf 3260711) (lf 999900283755282474) (lf 3260711) (lf 3260711))) (node (node (lf 15101075617) (lf 1144037459110920203) (lf 15101075617) (lf 15101075617)) (node (lf 14161600707) (lf 9372062984415078187066) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616135) (lf 8560289126291302236172) (lf 61029942616135) (lf 61029942616135)) (lf 3490135)))) (node (node (node (node (lf 286739) (lf 3244399) (lf 286739) (lf 286739)) (node (lf 29140078338053) (lf 9371720694350722990108) (lf 29140078338053) (lf 29140078338053)) (node (lf 14295801989) (lf 1144019866924793920) (lf 14295801989) (lf 14295801989)) (node (lf 1108016365787996326) (lf 7305631310497920057364) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 253963) (lf 1144000075715018763) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 9150395803058917769260) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362766885004) (lf 9371954915616207143002) (lf 114362766885004) (lf 114362766885004)) (node (lf 8523800679) (lf 7305703369191469744150) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136348821) (lf 1008906381149601846) (lf 117110136348821) (lf 117110136348821)) (node (lf 169328347856932) (lf 864790090273521716) (lf 169328347856932) (lf 169328347856932)) (node (lf 990909030104334484) (lf 882793492458504200) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3326217) (lf 8191147090228696973344) (lf 3326217) (lf 3326217))) (node (node (lf 6936696433977169445004) (lf 116554004594699) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12684992669) (lf 100063075024950) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424395685918) (lf 6124994649384040972300) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391803) (lf 1071965575314260038) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 9150422815860589019164) (lf 12148056197) (lf 12148056197)) (node (lf 1035937878814244998) (lf 109958679674952) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712016073) (lf 7305676346494193844244) (lf 16712016073) (lf 16712016073))) (node (node (lf 1695879) (lf 981879286095626284) (lf 1695879) (lf 1695879)) (node (lf 846771849111306380) (lf 7822284272944942678060) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448519) (lf 720652908340805640) (lf 14027448519) (lf 14027448519)) (node (lf 25233924214) (lf 8560181045397803286550) (lf 25233924214) (lf 25233924214))) (node (node (lf 1515671) (lf 102260353220619) (lf 1515671) (lf 1515671)) (node (lf 65424633159703) (lf 981883680853770292) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950537) (lf 891806189405683720) (lf 16711950537) (lf 16711950537)) (node (lf 3162391) (lf 891813892295540772) (lf 3162391) (lf 3162391))) (node (node (lf 778271) (lf 123154362794070) (lf 778271) (lf 778271)) (node (lf 11732696719620588290078) (lf 864793388808405050) (lf 11732696719620588290078) (lf 11732696719620588290078)) (node (lf 193520556818512) (lf 6051252709085342334988) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162439) (lf 8560289163674697580624) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 109960223064075) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 8265096193911231774748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532530700077023240) (lf 116555749441620) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040911055) (lf 7674737328758622568468) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570224147) (lf 900818886352863243) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 8486457131592242069548) (lf 16040452267) (lf 16040452267)) (node (lf 1513271053890756686) (lf 792714901499052040) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140204310388959) (lf 828755800259641370) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120407060603027) (lf 105562176667712) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184567) (lf 9371981916323250487348) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 891820483057057800) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 7674728331454972461094) (lf 3178785) (lf 3178785))) (node (node (lf 1297089473536073756) (lf 1117012563415990362) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 1597507) (lf 9371900854828492554298) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005126304) (lf 7305703363693911605260) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3293521))) (node (node (node (lf 352267) (lf 900805692213133323) (lf 352267) (lf 352267)) (node (lf 127555698294948) (lf 9150593952646429409308) (lf 127555698294948) (lf 127555698294948)) (node (lf 1695947) (lf 1008926169741606998) (lf 1695947) (lf 1695947)) (node (lf 974947) (lf 7231844335302459260950) (lf 974947) (lf 974947))) (node (node (lf 46732801122309) (lf 1116991672695062580) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959857203) (lf 9372062976718496792620) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 891795194289242120) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 7453376403172240179226) (lf 3227907) (lf 3227907))) (node (node (lf 10477894764999764770828) (lf 109960223178824) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 103916399583387) (lf 900819986804178998) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832803997) (lf 5682263784414951669772) (lf 14832803997) (lf 14832803997)) (node (lf 3244331) (lf 909828291610361904) (lf 3244331) (lf 3244331))) (node (node (lf 2617548835) (lf 1117019160754192486) (lf 2617548835) (lf 2617548835)) (node (lf 46734143692867) (lf 8265042170506912530496) (lf 46734143692867) (lf 46734143692867)) (node (lf 56631493189671) (lf 6124994653782087483412) (lf 56631493189671) (lf 56631493189671)) (lf 3490139)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 12148056227) (lf 9150395794262824747036) (lf 12148056227) (lf 12148056227)) (node (lf 47834058006599) (lf 9150566950839874437184) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 6125057704176870785044) (lf 1908841) (lf 1908841))) (node (node (lf 647215) (lf 819749693805658123) (lf 647215) (lf 647215)) (node (lf 3288703013) (lf 7822239236948668891180) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 1144034160576168026) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 891813891356016662) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447049751) (lf 100064618741814) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996995733) (lf 9150449850652492824628) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232641372183) (lf 999887084514967560) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 936849888300892192) (lf 3260685) (lf 3260685))) (node (node (lf 8117414155484147122316) (lf 1008922874092453972) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523358267) (lf 8486484158687564480566) (lf 8523358267) (lf 8523358267)) (node (lf 140202833862863) (lf 7305586270103599759372) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162431) (lf 1044957171689521246) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 8043645193033766928412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453701) (lf 8486484168583169130568) (lf 44535120453701) (lf 44535120453701)) (node (lf 1949898) (lf 7305703368091958116372) (lf 1949898) (lf 1949898))) (node (node (lf 7600842271574581133446) (lf 94565516541963) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 9371810775139363586092) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 101164465094664) (lf 14966972619) (lf 14966972619)) (node (lf 16712016057) (lf 8781695096670051434518) (lf 16712016057) (lf 16712016057))) (node (node (lf 1515681) (lf 1035930175722176523) (lf 1515681) (lf 1515681)) (node (lf 135802102669479) (lf 1144013269855027252) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354475966664) (lf 891809487940616200) (lf 136354475966664) (lf 136354475966664)) (node (lf 3293463) (lf 828759099599880230) (lf 3293463) (lf 3293463))) (node (node (lf 10671579287) (lf 9060614230) (lf 10671579287) (lf 10671579287)) (node (lf 4362477601) (lf 900822185827434554) (lf 4362477601) (lf 4362477601)) (node (lf 123710025212113) (lf 7674566187574735667212) (lf 123710025212113) (lf 123710025212113)) (lf 3293511))) (node (node (node (lf 319495) (lf 123154362793995) (lf 319495) (lf 319495)) (node (lf 12416589991) (lf 9371900838335818137628) (lf 12416589991) (lf 12416589991)) (node (lf 128106595147973) (lf 981901274516242516) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203773452463) (lf 8191264177221939052564) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403111059) (lf 98965106901044) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446957) (lf 981879282807259180) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206729) (lf 909808493555515400) (lf 15101206729) (lf 15101206729)) (node (lf 140754603065566) (lf 8191120065332397817882) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 120409073901723) (lf 981890277923356683) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526453) (lf 7379535399074901999670) (lf 12953526453) (lf 12953526453)) (node (lf 999920078253867162) (lf 1044942872669356040) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326241) (lf 8191246172719034187814) (lf 3326241) (lf 3326241))) (node (node (lf 15100813471) (lf 1144034161448697946) (lf 15100813471) (lf 15100813471)) (node (lf 6644342851) (lf 1144016568389910586) (lf 6644342851) (lf 6644342851)) (node (lf 1900740) (lf 999900281742016524) (lf 1900740) (lf 1900740)) (lf 3424597))) (node (node (node (lf 1400971) (lf 85767678558219) (lf 1400971) (lf 1400971)) (node (lf 10994520702000933650442) (lf 1116978477548830748) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698537163) (lf 1144034160575987798) (lf 14698537163) (lf 14698537163)) (node (lf 811059) (lf 8560009908611962896406) (lf 811059) (lf 811059))) (node (node (lf 12147925139) (lf 1144013269854748683) (lf 12147925139) (lf 12147925139)) (node (lf 3691405347) (lf 8264961099116549947444) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 1044917583901540360) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 8560226083593100328986) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397525) (lf 1008916276754251848) (lf 88521223397525) (lf 88521223397525)) (node (lf 103366643761306) (lf 900819988549009462) (lf 103366643761306) (lf 103366643761306)) (node (lf 53332690034767) (lf 6272559594774731063308) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244337) (lf 8560181059691454447664) (lf 3244337) (lf 3244337))) (node (node (lf 2886000675) (lf 136347495825419) (lf 2886000675) (lf 2886000675)) (node (lf 13490495683) (lf 9371846814931498893376) (lf 13490495683) (lf 13490495683)) (node (lf 108203214755541699262988326) (lf 7305586274501646270484) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 8043600157037493141532) (lf 12148121765) (lf 12148121765)) (node (lf 56630687948871) (lf 8043735289215570313288) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642313) (lf 8191093040436098662420) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1302673) (lf 900814492534374444) (lf 1302673) (lf 1302673)) (node (lf 103915460059301) (lf 9371765739143089799212) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449747535) (lf 1144037459111051360) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 1044936278686892054) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279781031942) (lf 1144014369970962486) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 828761849185206420) (lf 900818889037381684) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12618104422856248672278) (lf 792724797103849480) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244303) (lf 8191237162221244547104) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 116557293158484) (lf 2214846487) (lf 2214846487)) (node (lf 8523358255) (lf 8486511180285328752694) (lf 8523358255) (lf 8523358255)) (node (lf 1144037465621479630) (lf 8559964867118130970636) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3350935) (lf 8560199085085080240196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 11745419427) (lf 900805693153017884) (lf 11745419427) (lf 11745419427)) (node (lf 44535120453641) (lf 1008916275210747976) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 936849887495585812) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 1144008871808172043) (lf 11879587985) (lf 11879587985)) (node (lf 385067) (lf 8265042159511796252716) (lf 385067) (lf 385067)) (node (lf 16040845519) (lf 999876089398525960) (lf 16040845519) (lf 16040845519)) (node (lf 1810621) (lf 828750302701420570) (lf 1810621) (lf 1810621))) (node (node (lf 50031738740763) (lf 1144016568994218042) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076626847213796245654) (lf 9150566944242804670516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275530) (lf 1044931877552914440) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 882806693175001126) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 139647037456470) (lf 1318945) (lf 1318945)) (node (lf 141300197695665) (lf 9150485882748046737466) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490641) (lf 7231871351402665394188) (lf 141302345490641) (lf 141302345490641)) (lf 3490121))) (node (node (node (lf 1630343) (lf 774704900767711243) (lf 1630343) (lf 1630343)) (node (lf 15637815461) (lf 1116978477548617756) (lf 15637815461) (lf 15637815461)) (node (lf 14027399365) (lf 1008922872280514644) (lf 14027399365) (lf 14027399365)) (node (lf 7584210993) (lf 8560289130689348747284) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161240211) (lf 1008905281637974068) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 8486484153190006341676) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1071938082556772360) (lf 1728595) (lf 1728595)) (node (lf 17249067201) (lf 882806692369694746) (lf 17249067201) (lf 17249067201))) (node (node (lf 8043618172539944263818) (lf 1035933474257109003) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622837) (lf 837769593765707830) (lf 16711622837) (lf 16711622837)) (node (lf 15101305051) (lf 936859778536783880) (lf 15101305051) (lf 15101305051)) (node (lf 3309861) (lf 8560226090190170095654) (lf 3309861) (lf 3309861))) (node (node (lf 123705863938193) (lf 123152819290123) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 9150593969139103825978) (lf 13356277955) (lf 13356277955)) (node (lf 15570862244) (lf 8781541968785162420236) (lf 15570862244) (lf 15570862244)) (lf 3359063))) (node (node (node (lf 1206980094170578948) (lf 1008892084880637963) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11611234467) (lf 6862999537914772619308) (lf 11611234467) (lf 11611234467)) (node (lf 14832722117) (lf 1144037459110920278) (lf 14832722117) (lf 14832722117)) (node (lf 2023603) (lf 828753600967917590) (lf 2023603) (lf 2023603))) (node (node (lf 10537312389) (lf 864791188308672523) (lf 10537312389) (lf 10537312389)) (node (lf 12148170899) (lf 7379535397975390371892) (lf 12148170899) (lf 12148170899)) (node (lf 186922681647124) (lf 891797393312530440) (lf 186922681647124) (lf 186922681647124)) (node (lf 3514795) (lf 6494001599448057430048) (lf 3514795) (lf 3514795))) (node (node (lf 121506572230805) (lf 109958679560199) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685107381) (lf 8043735279319965663286) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701911) (lf 7305577262904345001996) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391797) (lf 891820490707484740) (lf 3391797) (lf 3391797))) (node (node (lf 11476967587) (lf 6715389547731715719196) (lf 11476967587) (lf 11476967587)) (node (lf 14295802051) (lf 8486457142587358347328) (lf 14295802051) (lf 14295802051)) (node (lf 131407277777063) (lf 6125012668180596998164) (lf 131407277777063) (lf 131407277777063)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p34039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7a2e0c0c10b813f2e02e8fca849f0174127428980ee0a227e7c0771f9d10b602f842c824f016c093408d80e602327e0c0751f81057603a815c82b701d40ad416180ea0582217c05f085d10c602f84309fc70f947f14fb980ba3ee2881c6dd0d811dae3b5827480c342dc030419180da032c0b38142831f064435f818ea2030ae41db82d8a163069c02b832d216110ce02f8432a1ff41d43cec7f70f390f2e35d86bf07890f0e1e586bd078543f67a1832d1d311f263cf87c88e7720d439d5049a09208f287dc4b30921410e06481188133026433290428473015c11c47218e42026287cc0c3095e02da87bc0c321eb12c405b46fb8df60202879c2e1016d1cb6408872ca1e310fc33284cca1df01bc84450ed865a41a2875c7af0e0943a600190e780a60182872c705218542ae85581cca1a30f64235506ba0d60262823c2bd208d1f0e41b87c28e3701dc16380b680cb014c04c871b106a1c140328005219141b602990d08f670264836811a8e3f026438d871f106a209438287b321a3434421050d581321c6c41a90d4a1c7017416480b6a1c3111426550df834e01b486f4769865a1da286fc0cd065a422286ec0310101436e25086f0a1af126402983d921ad436602990d7887e108a86ac7cb0999434e2e484dca1a3001c03147258e4a0262867c0530235433638487cc8de3110402986f0a1971c6c04c5043a0860b72864d0490471206e41c881b0cf5431e22c84dca17f014c85f50c58e121dda033d06100cd430e0298066a18304d40c950bf806a018285ec2b70ed142ee0299062a12f014c84b5053876e0b723b4c05320ea1fdc3b48237001e0014829507580a61c3439b9074a0d741ac11d479b90221e6a82ac09920aa073282cc0150132416437647718fee1dc285cc0b509b91eb641287ac8f731e7c3dc46fb8df6026238ec71d0131429e85383b8a16f422c0e350b580a601f403190b38e121c52858c0cd023142be27285750a8109ce03782728f1f20e43c750ad80a6067c0e3811921571ccc3a950a98d0e15e43c5508380e602ec1529082a14f20ac3d046f78dee1f4240ac099102a018a37fc6ff0fb542967fe85b0a1471a1c35650a1907e1fae41c87ea905720b441547238e46026284fc7e71006210a3eac8390fa93fd617783108ed71dac7fa82d8a13b0d4419d509ba06e0c3a84cc2ef061d425e223803700c9425634390938f0a1e9c41986ae8e531ca441b8706a12312cc05b508f897e1692846c8350ed51d964128764a1171d4c384c8250e11421e02b9086a113015404c906d023d1e3641e878c8eeb40dc356476d8eda1dd416d508780660182842c2ef207340e43564713906e1c4a822d04505b5420e023808ca10320dc3b6506ba0d61d9283cc1e10799419e02b90788ec306740b4809900fe1bee38d88350e211bde04c86fb0e491bae3b087690dd61bdc38287b720cd41fe38f80988de3026438d871f0dd61bc438287b320cf419c032507d904a1eca83dc7690fee1eda83cc1f7047141de1ec8517084d41d6030800302311dd641b8774a0e701e4838c4ad016d41be8368098a0d341a404c4733904a1cca836c73320d7209438f50698e423fb408c477b8dee1dea833c00708451cbe41a872ea0cb015401a906380c2418604c8815902a1c123a0c8110e81417e3d7874ea09f413c3b0505d834a046282dc8350ec11cf641b873c8f5f20d43d75059906e1c723e3c74110221f1a82bc74f0391415640a874e82bf01d40af47358e6a20443b3505382320184828c72f209f20d4382504d906e1ca2825c6f70ed141263b480990dee1c8a823c1f7046d411604c90438ee6205641a871a8dfb1bf440a4fc79f8e1aaa7fbc2271fed058e03a81628f17132430f90008e031c043c5501da03a1e32820c4ff10771f6c35786ff8dfe20c2381c703107540fe0418494a07b04f40b8503b8fb60bbc37f8783062140e6188903790521dfe41c877ea06b20a435747df8fbe1c0e38188270d5d40ce27084fea0631a5420d851ca05f19e4188502d8d0e1aba815cfe5005940a60e285b0a04f1f5c27f502589c615023c3c83d0f0d408e17d835f86be0c72810c5af203f1f5441c87fca03b20f43be501b85da0c4280cc5630d81207640e867aa02f1d243ebc82d0fad1fa63f4883d0e89405634d86d2a0271fbc4018792a0231f4c807c83d0fd1403628e87d3201720f43ef50098e921e064168780a00f0e2436050058ada102424650038ac611d424650018d563ffe2d78ffd905620b43ff4ffb8db61ae27fcc4e109f90a7e0ff829f05113fde1ab838506353fd641a87728f2f20d43cb4ff38dbe3fc61c386c08857017c2154fef8f6a3fb640887349fd718043414fe986fe0bec18d4fe7815202bc0164fe584021a0a7f1c05f096a10aa7f0c0d509f13f7e2b484909fbb06d42d04fdb8932133a7ecc56909293f5e04e80ab03d517062e085cd896213722e2c0bf05d116fe16586588b6f17342e286c08b4716fc2db86c08b3f12bc02f845307be10b2117c5a30166167a10ec22f043a00b27eac38f0d813f4e1c48fd18ae21b027e7c20305113f362b486c09f9718247dc4fc981aa037c0c94fc7904e3f1641e883a9f871a2c3574fc181be05727dfc68d0d5d3ef627884f300593eee3578673061d3ee610182cd049d3ede2ba8fb589ca14fa7d9c41b0895) (ReplayFast.packedGroup 6 0x11cc116821b029a00b2365c31111c913662a586dd13b646b441888010db627b426c86cb139226d4345857313d21e2c2d7897d0982100c80151ad8a961b6c4f691939f8626d2365c54b09b21b2c36689e900da01bc8d5863d116a1a0c31c82eb0502464a26cc4d9139246bc41491aca35f152c36e89db00da1fac85789b4a35b13644e491ab0a961b6c4f68fbf122a1a8c341806d00de0bac1809192a357152c36e89db13d21b7c4af86bd0d7601b403884df0a8a1fb43f887eb0fae1d343fe91890c7a220c45a808b2352266c20489b5092a15d426085aea35313fc27e80e307da066424a81bf098216ca26cc54b0db627b436e89db0dbe257c35d885900d246a427789b50d1611d42ac863b0c6e0b3c32991ab0e924624441814b016e020c24884d90a6d46ae2a586db230227b28d4c54b0d76466e23a85548a9727a48cd87f10f2a152c4ed85690c7a22d4360918f80da01bc1c0838b231d469e1c086c0a34715144e441d383be074c05b519fa33e1ab28cdc54b13b646548cd91a3139146960768174a347152c4ed859508ea155433e86d4a33f187c291897ca33701b4038854509ca26d28cac06d00e2157c2b3919a8a9746542a585711105152e8ca806d00e2152c4af91890e8a403c2b1856d233727248bf899a8a9746542a5806d00e21b542b9919b0e8a403c2a185631391466e35f806d00d605d40b981bf078e0d6447280ed0ada266a8cad19f126e466c441806d00de1b048ca88b507163fcc472895f05de46241b691a18f1a1d128cfc6c10702465a8cec2810c71466e3609199871e465e45a91958c7a27a28c9c36d126d46461408372a31f24dc472918d85de0db28c5c2e307894626036806b230d152e4da869b13da1a8c48a806d00e201ac2a5895f1f7e20a43a387eb07263edc49b89c923161b042b29188a31701b403583832313220c8c3c1c502e5152e4da869b13da1a8c342867f00da152c4e49183a15e43f68c087ec8a9724544da8071230624dc1be837506e61b042a5815102ae05647dc85611106049c4cd84e121fa1abc41487d509fe03b41ac88e4a30701b403782f523060db28c2c1bf078d460e3c8918190561aba8bfc4e30a891ede02b87b720fa412c8bed07f001608e28bdc071094a200a8bcc073017202da8bbc5630ab545d61ef8455085545ce2fa8819900e20628b8c3d90882459a87ac1b5018243d28b7c72f0e210eb615c83b7075945b615c83b70e461e741d6516b807a1bea8b4c0370876459e2119165a1d6018a8b1c1b701ae056a7e0c54f1f81458633085e70c8d447e03e911f0391457e1db81a100c145760d5832d0231456e0ad815f01be15523b6c28d03e21db20c3c1870d81456601a8062a2af00a406980d5086618163028682a2ab15bc360515387ce1a0a8a8c38d0635453e8278238a29b0cb48588735046d4196832823887830cb406490470e6a04621dec3c1077a1b028a5c4af0859452622c842aa28f098c6b1514589c614fa8a1c5750391450617c831aa27f12ec219513d88ae10b289dc169038d44e624e8802a26f0eec360513580621114899c063216601fa898c2cb05d144be14582e8a0af1cbc82b512d8e2201fa895c56d0d81449e1b582bf0e764234893800f04ed44a605d82a505d1449e1b581a702851dbe0f882750ede0842892c3d10841448e0e4912180fe447e3898750a23b1cac38a511ba116072288cc03121cd445e257842a8de73fb4379511585521b02889c517023d44464019056a21f16e426e510d82ca0442885c7f70c9144261ef8432a20f0da40a151058e12018a87cc3d10845437e25e80b68edb0ad43b68274a1bb1f2c26550db8806175a86cc03f0421434628e87e7103d433e8358714a1971c24861476b80de0a340f8876aa193414487350bd87c61a0a85ac1a9100541ee0199077a1ce414482e506b8e12439a3b7c75d0edd0d0640085ae86730ce433f8340a0cb41ec211476b856a1daa37dc06b0df5414e02b90c8a087015c835483d80e2436a375c0590dd520e60cf9064906f0ae4829483580e24342416c2c121bd20962519076904701ac85a4821833e410a40ec05f21f1205e0cf90ce9027067c85e481189364362406c06b21b9018e0298062828701b40a1423780ae08da040c06b010109d60378274828b01b40a2414780da051a211c059084501f6035807c88d301c4234442180b21082213c059084d109602c8424847b015c11e423b80ae08ea08fc055023d046e02a811a823b015408e411980aa046203fc06b00fd09de037827688d701c4235480b905a20723f1c82d0fc51d1e41c87468ddf20943774809904a202a3aec8250eb91cae412872a900720d486546e9906a1ba23e0c83510191e9e41a87c08f4b1e9c3d247958f4e1e523c2c7a70f091d363d3874c9003200c40047ef90061fba3f3c8030fcd1f6e40187da8f7f200c3df474b90061d2a403c81710111ef640b87bc8df320f437c47f9907a201a3cfc79f0ff11f463cf87d08fef1fdc409475f8fee1d7a3fac8110fe91d5640887548ddb20dc37647ab906e1eaa3adc8370eb519ee411867a903f208433d4819903e19ea37cc8190cf5005637c80148deb1bd400a46f38de60052377c6ef00291bb637680148dd31ba400a406180a60182823c057208d4176066805520b906460ce8190a0470dfc811429f80ee)) (q (ReplayFast.packedGroup 6 0x276e1a489daa4671a8c900523186c6488a14fc63b053e18da917c475092548b613d8638a4571aec2378490a45315e429f440787f2101c01652279a423cfc21d8f40a44b1a74911c6e30d7147fe039807723fd453e8a78062a443402c28f521f8c4a175a90ec5710712486e37186c0a43301e403a85650ab147ee054809b00f201cc8fd46f38de620821e6c1e70799207e40f87db09f9485e2b884909c03383470081691af548362af920ca42b20a43bf8ff4a427424c18852119c1205a46b94d8b9b160cb46d1520f90521dfc84c520d80f201d42ca8558a417138c27f52098f061f6c819520789fe481618892038f0a1f72900c6df0da945c62509170a3ff087c15747018d5e1c0441951fd80f201dc31d51fb89ba12428fcc5790a8147de018806323eb42cc40651f383b60f1a45ac387116947c682881188cdf19bc33a851ca3df081c34151ed80de0ad439151eb80ae07bc374513d87be44f28f4c0710946200a8f3c2c1035e41fa8f2c0bf23c706d405b51e1897a10c28efc1ff0511477637e882ea3b7459421050a1a14215028ecc0c10172360a8ebc53d08d5475637086c0a3a706940668142a3a3433426651cf819203346b751cd81ba058a8e5c6ed0e0d472601990e68f6701543d951c7809e00b28e2c6dd0da14666352868284eb0ad40f8828d04e941be0db80d7024d27ce25d843093db12d48e249e9833e41bc08e49db85f20e3418e49b586020dca4cdc571011606624bec4bf0b7d257e0df85b091cb200442148b585c60f32441c5670d810d6e068815a821f27a44cd810f13da0d6c4ed44d989c205d480b84fe86b722d4441810f13da01b403584d9231205d40b9895f01da06fc37188e506b60e141e344d989b227cc3a4874d0fae1f8c40289b50afe13847fc897d0b5d27a6087852d13d927262eb893787da13f245ac8b5126e27224bec10f13da13644f986910a3a10dc29a897c926f043c4f6893713b714cc4ed493789b227cc08789ed00da01c42bc91b30fda1fac3eb87e30ffa16bc2968535133625f44da84e31ff21a4421b851c916b043c4f6856523321b04371895f09b227cc49b8151233222d4036807100d6471c23a8daa853f0b3c14f48b593d2159408789ed09b227cc36086e3116a257c0cb8151126f0e5c49b48b58c7a022c45a51c78aca05ec26c806d00e201bc23a85591da618dc16784bf0cb147161f2842ca383022c15851bd8c6217628d8c7dd23470bb43c2830ea32b15e42d851938b12151a8c7c4e10faa13f2087c10f09b227cc8c98829104e1f543f58fc5231e276c8ca91bd1392468c4cd891508ea137c31d8637059e196425991b109f9468e8d191baa37b01b4038917f0a8a266c26f91baa32f13bc287518fa32e01c48c988290fd601b408791bd133645fc4e48563106220043ea878f0e8e01bc8c791c51106022c8e091a9235624da8e2c06d00d646240ba895f01da239411591c386b20c8a8e0c563011605440cb49158ac61a1c23a8555122a18da8dec4d913e601b403891a3236627242b091bb8812143a8dac227063d46b62bf85b0a33f0e141138322922b18fc2b986c68a970e1436041e185f20c7a0b7c4090bb9043e071806d00d605bc4ed854b02ea220c08788e5122a24dc0f0919b8f221e047fa49158ad62164034806d00d601bc1c186c113d218f48d688b48d970fb42ef454b8e8a01b42a589c900e2403c8bf899b02de276c3a4882b09b227cc343919f13d1043e2a589c901c6043c813899a8a9705bc4ed80e300da01ac2a584df09de266c27f87d30fba1e343a681751106078436589368a9705bc4ed855f01c6466c26c89f30ae61a1c2a5883f0d8e18fc2af89150aa218da48ac4750ab51b2e2af84d913e60e0c0a8837506021b0448a86e5073a257a2a5c06d00d61d1c3bf878f02ea220c0f0893702a2152a0f0c4d913e601b4037836d074a0bbc48a839711ca257c1a2838d0dca07841e3454b87060dd417582fb0d9505be8da899b01c6152c071816f236a266c8dd9027139216bc2b9919310521d1c3c787d509fe19e48de51bf8ac6466a8dec06d00d601bc0ba836d110624dc8d7c565235d46ee26c89f309be13fc4da87d50afe46e28dac16f09b227cc8da84ef234627243f5857923731ff42d751b581c601b403591b5110605d43a4882b232546d60b780e309b227cc343856f021e2394357882910621dfc4008ff50b5e24dc2b98579139246be0a8855682df46bc4cd80e309b227cc343806d00e246e435588290e8e1dfc3f5816f0a8646d44e48883021e23947fa8937070605441ba82eb062105be8d7899b0fd6468c3bf874701c613644f9806d00d615cc2bc85ad139205bc2b085571106043c0a888e51fea24da8dcd1af133614348dbc6170bad46d6071806d00d605d28d9c5790a85468e036807109be13bc8d151b187da400a8d7c0e3235e13fc27089b4a35f13644f986871075409e036807122fe138c81387eca35719e41b6454b8ffa1ffc3ea882b09fe19c435744d98a961b7c4af86dd13b613643c9874b2312220c4f486bb10b201a4036807100d618f445a808b2356272423a863b092636ac13f83fd081a053c01651ab8a961b7c4af86dd13b613643c9874b2312220c3f787910f021aec0368071235615148bf86791336102428780e3021e1b2a8d6c08b0d7a0a0431d82af1b4a) (ReplayFast.packedGroup 6 0x189c28052df80ba333402d8cc525bb014442989e88a0327ac4cc89b30a2a146c28092db8dfe1aaa969c05b198a067c02e8ccd19b64b0421a80af015601441af8857135e169c2d089e10a6e106c28a851b082e13bc4ec86a124ca336421e86ab10521a0c175881b03f60b041969048a58310d4057809d0b56141c96092d325b3137466c52d38b564b4a6a9c4391aa54b4e9608435015e027426e92d2a5af1efc41852d5911207144b252d38a0e4b4609a8d468ec301b43b052cb85821da2960d2cb026a4b02967c4dd1cb94b363bf8314a597141c21a80af013a017c96584dd1c9d4b2e283843508764994723840925514b261308e1ca58f017471482b700b637e409b8e11258b067c3b452c384c638ea960c507086a02bc04e92c109ba38fa960c43506be14dc286805f086a141c93292bf9f124af621d8f80a55b10d4932529d801a109a94ac18b01191ca6055801f002e05f4921837f0221141e21a835f00be257c2838d4325021ca471e850d0a6d1ca6283805f12be016c74b805d1e8203247798728a23b03cc7ccc4fb0a6d1ca602f91c91a85141e4af84c3015e02ac02f805b255a04d42838df71d5a00cc2d087290a7200440658e670aa24474754450792be4ab409a8449098602bc055805f0a0e394472985a10a723e640088003019a380c2a88e4d223b11ac83587c49f33017c7cc90bf04c2386a7ccc05d00be389c779c7050e5e4572760c0310a17433c03f4507886a0d7c4af92ad0a6e13ec09b84450156017c00f803301921ca47908f990a0e142c6da8ddb1d8205940b38ef3090215540ae4ec180ba017c7ab803301e61cb438590869b6b05b488e4729a55a10d41af84c9026a14dc27d81370892130405780ab0b42169c27785610a1e3b043948db50d8201ec24086df22ee27d4442929502761ac40e288290e8e05ca394c03302ca1ca2760c4ef0ac2143c04e8017257a36d4240808d07024a726dac475092136a66d48ec102d636d26d4c16d02ce36a295ec383253a1544240818ea5771ac495cc6ff1ff14ade33c86730a394ad63978118a56715b48dd52b18d0e1b1a957c4750c6d27a619682c113d14ab6264895f00be216c02e8d2500b633bc2618051026a04dc66a8d110192067c876805d00be0b0469252ab811612524afc4c906be10f421b89f50d6220a43ea895f133e3fe44db52a580b604e24afd2a512be15b421b843f026a102405780ab1aaa143c27785a0a4bf07bc92f52a5899210f421f84c31a963ea409a8cdd019210f402e843f1a5a3ea442d81371f2e067c16092a4a55310d4953c35f0a6d4a9602e8d2d00a243b2951c0ab003e05749248162a543138c27e87d3201e15040b38191072a071a94fc11102714a762b180ab003e45dc248818102b5485690a86b0998f4a6c6648ca902d2331a94dd29b195e05ac67c529b82da059c656495f887e10dc6a0850d0c2e13241af89f50d6220c4400805b12be04e288ec07f223a03ca94cc06b00e232dc2408d44a52f4a046a1529592b213244b0435f8c620d7a949d1cb00c54a4602f8d43087a352a942c05f19ba10f466a5167802600148b34fa980be016c67b843d19dd3e5e02f8d19087a34421afc36706be3e5c7d480af01563fec2d34f979f2e0d9c7fd92630a6a262c94292929ff71a6c7fd527f837e04e293ec38324f93e5e1b186e306be18c435c869d1f623ea49488f9724fd4a4e29a89009f2f01747cb8f46a52314d44bd528f806e4a36031928b87ea1eac383528989c240c2943c96d01da21b2941c05f250610fc2228e44a507017c66a843719a54a0621f84451efd3e5e2f58f96a4d31a7c1a792229f53017c9348fa90892356a934c43f087a35a2933d0bf0e0a08d4401516987a245a27d8c0af01561a6c2d34fab847a1cd408f4f639f563d847ab85e71ec53eae7d88fa90bd23eaa7d8c5eb0be23ec21afc35f0d6e49bc05780ab0a6a169c933435f86ce14b429a926325060d7c934891286bf49bc94180ab015e169c29a927f06be27c4943869708364a02943c98b250b0e744a149f192ba0e744f8528380be017434e861286bf02ac93780af0b4e49fc29686e3244619fc342869d25024a0c20d89f113b226641d289350b5e0df43fe83c70faa076c099903311020d7c07688e2a50749bc371852d0a6a262c4b68977074a24942d7837d0ffa0f1c3ea81db026640cc436835f01da2332940c0ab015e169c02e89bf135e26cc2d787fb1f8a1b1c2f885e71ec149fe02f8f8a86830d04421499b871e266a93ec56502a2064a93dc77f062149e61cc88028e5303cc39490e6a4ef0dfc36052758aca1b02939c05d00b60c041a1527184561772937c36724d549a6480890f120e49a4482526d80be0174309526b8d3618c47fd526989c240c42d7900b0ff5499e7c99265815e027426e526380ba016c19c506d8e161ed421f906c875b06841d65261a0a2047292fc2b720a51bae3758238a4bb1a04104525b858608e292cc4cb220b44143e652578f5a1f1292ac4bd0859494e782843f1e0d4946327860ca49f1a8c369524d8a9e058a925c08d24930e0c7e8524781b6049a922c40f00961772921c17d06b51e863eb87a0a4831a2c342868919021b7432686d2a47f0df44da523d8fd205ca91dc37d0d8148e635086d0a46f1a243554ff18dca3fc2903c6710ce6481a91ac56b0b9d))) (q (q (ReplayFast.packedGroup 6 0x14471c8e19104a43ac85f4cc59c7e38ea20cc05b198a37e422084870b9237ec6b68deb034610641318df08833016c6628031088237ec02e8def00a210641308dec9c0f07ec4e184350a02016c703851724ca37e2703c1fb0a02270c253811d086a017402d8e070882386c9328df91c5206b47268d83090239541318e3b1d3301c402890e89c9b10d49328e3f25850efe1df91369c7f00c402e8e2900a210649644e1b815e02749674e07815e027496c41fb8a02270c253811d00b610fc21e8cc519ba145c7038e0d0baa332c0fd805b198a06b40288cdf0def1bdc2674e0d80d601c4654848119ad337e02e8ccd03de07ec02d8cc5035a0144392879f0b1e414c36180af015a1784320865919bd381e2d6928493870474280805f1386381c727805f19aa11247298e3700b637dc0d6849d00a2383483f87090baa42fc70d4e3780ba017c71382b704c638da706c05f00d601c46bf84811c99381e09a811c9387047428092ad026a170c02f85c70d8217244e18e0e999f02ac00f8163070605724e1c05f19aa016c6fb81ad0b5615cc055847b090e39346bf8071094600c46678e031386456c0b291229387017c02d8df700ba389c056809d00a20da41be838105d238dc196916c8e534b5c225411d886a02bc04e805f1386047470684871c0e38f46e984dd00be350c2e485c71e261b043948ccf1dc1381e08e84351c1a11ec4e185010ae6016c7038cd119d6351428b92650b8e1b043948cfb0ab24b42703c501023a10d470680af013a016c2208e3f1d3e145c70384dc9c7f38fc220811d086a383423d89c30a0215cc02d92650b8e381c360841b0a2e1ca474c8e630ab214f431389c69c0f0fb4299898d1c0e26ea71fc11d086a02bc04e805b09ba172409c4e0d823a10d4057809d0a1a38fc8698e0c9c7f016c93f411d80be04742868cd11c7a10fc71f411d8a02017402d80511e36129c7c38e3f1a8e3a6c7a28441035a145c7ca85d502663cc478b803521ce1c143d7872f023a205c004801124ce109a7c3c5011e36129c02e805b087e33446908ceb253204cc28b8d0d00a227a278dc50100be38f47c481331e2616b402f8d431e363c4a4e1c50100be1aec2b484850ac611fc95192d31f2238f47c48f871dc214f409989c30b5a3c4a969c6bb0ac64a8c23f84850ad2351c6688d4519f614f409989c30b5a34327c8c6bb0ac64a8c23f84850a02016c21f8e9b1f223b9428b92d18a7a26aa963c6ff09f94b060e285b2a553129c02881ad0a2e214c874c2b710061ecc38290e8a52b18f44545273a036241a886c1f720a5419e15e9066a19f252416b899e9ee727d416b89649e5f0a54867880c9cbf33fc70ec38102b5106615b81ef052a1062709c09d002e4a5220cc6fb0102106438a87650471384634687752035140670885011c2638742dc8e5e9c3b384c2808e1d1cbf04d46a44e1d8a0238447098e1d1cbe017402d85bd0b6a16ec79781350a4e34846758d0d0d821ca467d80cd058210dc6a0929900ba34846a585d51a3a07bc02d8ceb033e126c3d9841b20a53cbe2808e1325a13c760a88f1986020dd272fc43d25a138767098e1c9c631a8c9394e2f8cde17ca709ce110a02384c21d844507da017c71785b91c6138be02f8e2e9c27384428092c100be017402d80511c2616e42de85b50b76397c09a85271e321b043948f1b1f123a6c7728f45088201b40668f950baa3cc401a81ef217e1c1439786e90826205a78dc01700be017402d801f087e112474b8f8d1e82067c2ea8f2f006a07bc85f87070e161d6c3aa821303920c348864f19a5023e02760d0931fe9397e02f81351e2e10fc7894e5b9e3610fc78e4e139c2604d40998f189c27017c7098e31826a3e2a709c43f1c26170c2e385271c61395e1318f729c6338c409a8f829c63121c36081350e523b9c6678dd69c2704d47c94e11a582384470989d9083626ba709c501258238443138e3106be278409a8e131a9538c621a80af013a10fc2208627026a13747ca4e2f826a4afa70fc05f00ba193430a4e079c0e1ac2708ce1d0a02384421a80af013a017c09a928109ba4afa70ec50100be04d46a14e138c3e2772708c5010a1a4aa2702c8290efe406a280c50100be38147278e3d1c224a0c204805f19aa112472986b7086a14da708c50100be33547028e4f0892394c9418e5100b637dc02e8e272582027400b85bd0b6a16ec707819f0baa386c360803503de42fc383870b0eb61d54109821103920734186828b02ca0ed41c8808d1afe05a41488e0306de38ba703c8290faa1412702c05f0a0239442dc92ac8a0310d4057809d0a0210fc2208e051cba443c72f4e058a0210d47029265087e38fc13192c71c753816280843b087e4b0404e805d00b6005c70385b91bf238a472385bd0b6a16ec708819f0baa3874360803503de42fc383870b0eb61d54109821103920734186828b02ca0ed404683911b0605a41488e0506de38c2703ce5b1c9217242e38e1308f63b0472b8e0709420f64951853908d61f142ea8709217e387a760c4871b0a333e0b48ec0865f414440b41fb80ba333415b8263199d07e60fd81f90df10cae2f882c320fe41f4213801107ba0f6c844832f06561aac37c88268a0333442809285826e3322280ccdb25a6016c2dc8cd90a4e4a1421b843d093614cc66292df0836) (ReplayFast.packedGroup 6 0x3f7a148c5270a6621c443a888909c21a2c3ef851c828709cc458829103f60474019805f00ba016c87387050e5e050c7aa8eab21623bc20a1c1fb023a00cc87387050e76017c02d84c306c20d444ac890f0ed2399c0ce80cb02ce0e4c0a147698066439c382872f00be0174064819f19be059c8ae8ec6852307ec02f805d0f3e0a440cf887d1bb237042248ddd04c6373c15b87689163047407192a490fb04740b6879f0522067c0fd80330156017c02e801f10b6130c7aa88b102b60dbc43e48b180ba017c7aa819f015a00841c1838f051221f67b482bd0ed1216e0cf8cde8523047402f805b1d2e3aac6cb84c305211e7e055809d003e005c0c08e1d01190a46056805f00b600840b6887d07060e3c14488b11d160a3c1488e8f04ba39ea139c1a1086a02bc04e827309b91466859908684e707ec08e803304e641ac3a942738b5607ec08e80ab00be017402d801f039205940b682731b8236a46cb815b0a320dbc1e08dca8a3302ac0b2801f00be04740fd82731b5205742af8df484e715a4243847d04e637d2262c5691be909ce04e8165002e02340b380330156017c02e805b00a2007c15182a90702056c7778ec31da23ba47638e6707a642fc064885b0e0d07ee02f811d1a8607ec09b8d1104e613146ac85c30b5614646fa44c58b56017c02d8cef033e032408d87330ea61ce43cf80ab003e072428c816502ce33fc0ae85690a721b042dd8d5b093a1632139c05f00b633bc08e8d4303f604dc688819f0192046c3998753086a49946ac84c3039205940b682731971130e2d6850684e7017c02d8cef033e032408d87370ef63fb402e8d25013a014400b808d051609cc6978d53053a13242628d3710ae0adc390427380be016c677819f0192046c39987530e62420402e8d250156007c03782bd03ee1ecc13984c306d207240ad816719fd354e04e8017011a0a2c02e805f1a4a0a7469b82b705b533560b6807e99a7027400b8ccd8542023242dc06f03ee1bb218cc03900fd07ee02f81fb1a8604dc18c856919a50c6608e805f1a8607ec18c81371ab2344402d8cef033e16ac064805d1a4a16ec6ad849d199a07ec02f805b19de067c18c8d590b560174692811d013a005c0b2816d1972023442d8d37053a0f04697485b856e19a4028885b0ded334e08e805f03f616ac68886c10a33017c02d8cef033e032402e8d250a3233360e487530e66457228cc05f02da32e4055809d00be007c00b816502ce397c046444d82da448a18cc1fb00be350c226853300be357402e8d2500b633bc18c861f06a20cb448b431980be0174692805b19de0d4418c444d8c2e017c2608d43089e1ef441786b106a2017c35b805b19de01746928319865a246a0fdc435015e027426e805f1a860d9c02f8d591a86016c67781371a2211342d6851913c20c641f681fb0b1d113602f811d01c610d405780ab1ab60d7c28385a10a6e278427785610d16143c1f6831993ba187c098c6ab25ae113208ec435015e027409884dd0632047402f8ccd1a86350421b8d46999b047418c8dec9993017c6878d15086e34422c7c05f0b1e353c6ac84431ab9163e6a98d57086e359a280c4371a510cae69a84371a7504c618c811d00be0cac280858f1a2204c466a458f8b1e334c0988d0e9387098c685458f8b1e172409a8cc88b1f10dc66681311a2914061958319023a017c6a18d411a1a10dc2e48d4686570cac2d58319023a140402f81a3138633446a18d41094e10dc1e88d470b86163c6fb8cb71bea384c0c5838b1c0d37de028806b05821c922c7c05f1a86016c6758517094e02bc05687b90f3e109c2c785e10be21b0c32c8d4c93870c6402f89c3026a33526fac5c70d8137c602d8ced086e33ca6a9c43d1aa5270e08e8319138537b609a8ccda50633624e1cccd0872270a666c5dd04c204d466e49c3826a334a195c31900ba348409a8ccc8633017c02e832b06323d0409a8e268633270c01b844706561404055805f1bda37c42d585c30b92171c6fa81a31bee38f43608df91c0e0c647f4838b2486384c66f8ee102d2374a703c01f002e149c0884df780be37dc09a8e529bf3059466f4df780be016c09a8df71c6e1da26fac05f1c1e04d47894df1a55a37b64e184450656017c7c481351c9d204e196881299bf446c8734cd78e0a439a662c2950101270e02f811d06563dfc09a8e448657110421f843b0a02047421a80af013a017c4e18cc5257e137402e8f3f0a2e06b425380510a6626dc42992a913760cac35891dd0cd93316280811d087611044e1805d026a38947258263255238d24f4c2631ee1270e02d8e95026a37d20fdc2610bb9047608e813503f5106602d81a3035a338a0fdc5011386129c08e805d00a207ec70384190a2e331466b84411cba38b423d85c91cb2385403889e899af129c02e805119b2333466e847b0bd6335c41283d90f62332e3e18468998b14044e1811d03f6381c20c85170b56129c1f686170d6e331470684510f7a20bc35889f519be17546654cc5823a14044e181fb1c0e106428b81ad094e01741318cc51bda121c2408e291c763a6472a4ded80ba01446c18d751af211ec6c0807121d133162538419035a098c28b805d00a201ac662847b04c237c47108e191bda42fc93392609be300c4035805d00a243a48738e170e0e0a5438980809bdb)) (q (ReplayFast.packedGroup 6 0x216c09b83b7199114063a9874f0e66200c20bc41702350af6049885b028604740f982630b1d09ce02e85011a4507ce21a8263026e02bc04e84dd0b8616e42e3853303e507d6056809d06c20ba20f9c0ad0156027400f83bf0d820ba41c782a70702056c94d888910ea221428b861f1ad1024e42d81370286047421a843b012607cc0fa805d090e3c0c06480af013a421c382872f1972443c78f41f583e6050c220811d0066216c09b805d03ea3c2c6d882611df6098c7978efe83eb0474064827283e7024c0a184410876047442d8435015e027402881f3057a13740cf8033019216ac2dc81f5089a432465c8de704c637420fac487219232e472b8fa483e7024c0a184410876047401980c9086a017493285b90a6607cc8648cb9090e3d420f9c5b90b56067c08e80c9028601740f98dbf1ea205b482b8cb883e716e42d5819f023a03240a1805d00a211ec4f48d2f0baa11346e18dc71b7212841ec8517197226ec39887390d621f0c37687b9105211ac0fa81f3104a14ec344881a9a5f03246e48f6119aa45bc65c49e980d601c46e1409382860474019885b026e34bc6db809313d2439c21f843b00ba3d3c06480af01561c1439787a71972205c7ae8413082e12042d08f5b1b7714e423549e9887610fc0198051057a36ec6e290e713d2371402882bd087e00cc06487050e5e205c209848104c63de4796807123d53716220843f087600cc06480511f463ccc87381ef0e0a1c1c3978481102e3eb420980710dd936ee02882bd087e1104130825d1ef90af60cf80c9210e0adc38287090e5e416c40b841b082e45f2049c43f0882024c15e82611bc50af6220843f00ba0af41308f5e857b00cc21a82bc8127110421f8033019201740288dbb1bb23d7c0498f329b7710fc02e8dc51b763bcc85f4dd98d6e10d401980c902da439c383904d22390af6873816d00d60b0415e409380d6024a6dbc43b087e110401980c900be01740288e5b1e0e3c9c6ec8db700d6098477e809383de024c85f8413239537666ec82611df9376602e8f07006601440f784811e4a01c41ec91cb210d024e0f7806b217e1c14397905b23d6046c20a80930471373e35884e3258d34be2b48d2e9b97263420d89989b83235c20d88e29a5f04dc064803321ce1c143978cb90e0e1c4c2d5843f00be01748ae92531eba067c66f8cd50b76059c6e286c10f3e3b2268ec4f90d0533fe1a8891a92bf20042d948b186a2243a42dc143023a016c6978ceb0192216c6a3843709364a446a0895f035a145c67f8d331b82373c697811d00b633ac064885b1a8e050c24d84371a82257c0d6851719fe34cc6e587310e2622c4948805d1a4202b404e80510baa34740f786ed07b2351423f8481077a32dc89780809b9f34bc0a1885b1a8e10dc94c8d4099ff016c675805d1a420adc94c87b292bf22c4697814310b6351c02e805b1a9216f44af8cff00b633ac02e832d1a41372e697811d00b633ac064805d22ba34826e0c03f04be3472118c03900d603240cf8cd50e2a1c4439986ef100608c408c4d978ebe0842697c11d006634bc8734d598942354e1ec84689a5f1c143978143087e047402e805b10b63a6c7a280c922b9216e42d88b0997306b428b811a828732e408e805b00be3a5c064843502861f7c7c48d2f0b7a354a697ccb900be10d408e814300b63a5c3ef8f89019234bc6a9cf8b035a127402d805f1d2e01747a0805106720b04196884920d134be65c805f086a050c02d8e970fbe3e2402e8f410ae6141c1968cff8672243a03ec29500f9334e0d68118997304dc0a1487d85ae0ee242dc4350fbf02bc04e90d283f706ac9654143823a017c02d81431ce2032402e8f0503f609ce7799086828704740fd803300be017402d82730286216c3ef8095033e3a0c7558e8f088a112426190871d423abc383870b0e1e1d6c3aa87d1039e016c02f805d1d06175473d81ef099e0b5c10847df83f60474019843500be017402d887d1f123d5475580c90fbe421a43ec1fb023a00cc2618cde90b7050c0fd811d0066017c02d887d098632e442d8e96997321f426181fb0892050c08e803310b632e2261c5ab098532e602f805b04c63aba43ec14304e607ec08e805f1f12016c02f8eab033e0324019843521ce1f7e66f87070b56413407984fb06ce14da15ec19f019200cc02887050e0e1c2c3978803209a1d5440b80f3039213ec2d5857d254d050e13981fb00be016c0a18eab033e016c02f8eab00ba4b2c7aa4143823a05b40b281fb00be027402e805b00a2005c222844902863a5c7418d971d423abc04684810516098c7548e8f058201c424c90870e0a1c34401877b03820b620a1c165023a07ec222844902da050c02f809d00ba005c15e8f411b823d347ac808d04c6120479c8f5300e212643ef8cd31e560ae441c47df84c6098415547698ac6124215ec1fb05824b12148d087056e41820a1c27303f6047402f809d00ba016c00b86bd0d7e050c2e782910fbe05940b3887d088a1da46d48ec71dd2023424082a305523bbc7688ec300e2126473382bd107121f602f8dd90f3e3bc23efc1fb023a050c13986bf0d7a173c2d5803300be016c3b490e70e161d540e4819f033a399a3b4cccf0f3e1da2148c2730d7e1af40a185cf0ae6047407180ab003e01ec0b682910706063c0b187698aa2) (q (ReplayFast.packedGroup 6 0x1f6010885b02860474049807d098a16e42e481cf0342016c0d78e74839f110421d80330b72172402d805d00a2073c7378e691cee39d42438263094e3634735806b04bb0adc83141cf888210ec2dc805d00b601440e7825d1d4a3a047538d95094e098c3cf8e8d1cca0adc843806d20c1097602d805d00a2121c23d8d9f1b1e36746cc8263094e01c41488d90839f00cc2d5816d19bd01f604985b90b92016c0108143023a338c67a8419098a073c20b807d1955073e253805b090e1e7c676847d19c20f4467880cb02ce14f423587c7028901f602d80210126050c42d85c90b7233d420c84a719c6170c2d5811d007205b403e8cf7039e0a2c88f41cf8042016c02e8ce7028617ac253885b015a02740e78ce524be33a41df82e8839f008402d805d19ce050c253885b00a2097467482b70e421d541db81ca80fb016c02e8ce700a2098c67482b70e3a1c4c03e826119c9024e02d80210a0e33cc42d81430a0204747d485ab00b604dc2938ce30baa3394049826319d1024e02d805d19ce07bc01f849b056e073c82d80930d6d073e02d805d19ce07bc01f809d002e1c443a787590f96335410884cf19560a2c16b808d02ca073a35bc05120b608e42f0841b1b96214c374835d01ce3702283c1430042140402d885b023a00cc21f84411d6604dc73985d51cfa42fc38287070f4e1c4c66a8d9b09023564758450180b637c421d843f1d4511362b6850e882b138c27e432b8faa1ff42d9431992be20c215ec7030d8d09ce01c844c83e71d8c11b4093882a08e2010c143023a216c0498273057a008421e813700ba07cc6848d271a5a130c038831904c6347a18cc05d026e342415c819f019201442808231876e07320f9c11d0286216c0498273057a008409b823104e607cc08e814310b6024c15e8021098215a424885ab09364b7428b82c10656141c038806d1ac234042dd83188a0f067c24d80510cd21bda195c11d0286216c0498273057a00840cf843d09360324028832b00e243b2195d1471a7108c624d80c900a2344c7cb807107b21754683803f03de00543e4846883e7050c08e885b012609cc15e8021093604dc06481f31a263e5c03882310a0e06b428b87b3056e270a118c85b026e024c0a180af015626bc20d851713b2345c2d386a11c3d07ce08e814310b6024c13982bd0042130c42b80c900a20b040cf849b21d9008609b805d00a200840f98d29046234520f9c02107da04dc0f9803900d6032402e805106563424693819f19aa12841ec8db50e2a1c4438b87330e761e9c401875519724a84235432b886a01441188d0b1a260adc250832b035a32ca195c05100d603248764231807201ac064819f04623352010c137019202bc055805d00a200842438cbb195e32c403884a107b2067c0f98cb5056e27a419585170f8632fc23585b90a721682010c435026e032402e8d5f1a52345465e84a107b2067c35b8d3b0042046c39c87b9084e17ac1318d668043145c6b2802106be0f0620485368043122c09b8d15033e017469480ad004216ec36082a7195a0a241e08d308d6f067c6af84a100e201746648d2886331e7c36042bd84e611ec049885b026e0474064814300ba014424082bd0df61adc4128d291a2a067c0b6831904631c5438987330656046c04b84130461209608e80390126216c09b82631f2e067c261844c8d6f024c42d86b702851bee03586b7997a10f41318cc0857b09cc240847b0126050c15e806b197a10f466088530836189c42c42bd84e6120423f847b0126216c09b8143023a038c055801f057a34546858caf09363e5c35b81ad034a345c67c8551199e06640ae46b78072017468482b700a21bec14a8d1a857b09cc240847b0126216c09b811d0192050c055805d00a2007c0cf82bd197a32c465a849b09860adc4f485010a2e072465f81652536171e2a8815c857b067c049811d0192050c02e8051007205b418c844d0e26130c1958d29056e34ea139c09310b604740a182bd04e61adc95681370b8e34fc06485ab0b72348c1e88041033e11f441284a7089a32fa412c05d00a2209468f8231196920960cf80c900ba11346588825197d348e0cf805d1a4634d46aa82b71a5d34fe064843500ba342468582b724ca16e468b81ad1a5f129c687c5170f6532ce68b85b924c91ade0a1809304e6171c15e885b026e0474064805d00a232cc25083d90d6e348c6878d35056e067c87646b781920174028804108721adc6848d1922ba1cc437681ef1a37098468346b788720104064805d00a21adc68f8d3f22ba1cc437681ef04c2346a35bc19f087203240718435015e02ac02e80511a5e34b435b83b7057227a42808517039a071c69585ab02da14dc2d08cb10912465a697c19f1993032402882b721d932ce21a805d00a2344c6938d39033e0adc1db8501039a16ac9324cad8d7a027400b8381249527a60cf87b2904b06b428b82b70f65171e20b8435015e02742c7c4c509b9105e036806b00de02b4055801f0042105c6568cb306de0a241c7815a882f01b4038879f08fa3402195c731082e1c72139c143012609cc15e832b056e216c09b8cc9033e047406480510b1e171c26181cd0a020d8442645c784e604dc664819f019202ac00f915d065a1cdc399879d0ea60eb40e3836902ca059c0ad8d028b1f024c15e81430656) (ReplayFast.packedGroup 6 0x3cba8bed2030a05443e887877c9eb713947ad85408523021c148516f8276064a8b3c3631eb945862bc857f18e534d636d8ce5097e34d27adcf5b0a3d455e25b85a0a1bf017c86f514d805613e2878d0f12049451e8078fb6a26f15d42d8512fa2a610ca891c0a30b4d447e3459182a23b1a84369511b844e176a887d00f0a8143f68108414a1e31fb43eb8414a1db15fc70c50eb8092065a874c6312461430609b90c08f531ea41fa50c98ae61b52858c57325611fee29f87fb0a89429e1b083bea1371a3441d84149fff3ffc357508789c647e2840c3fd0bb92e0e3468689170541ae2018fc0a0af076c1e15041a02a0dca81fc8910c7a23a281bc0c11e61409e10c85dc9d0342bc2ba8e808ff704ec81345438b5e1fec2a1502f86ea0ddc03b9014a04f15cc764501d80ea01dc1bb50178146168280ac307061200b27fec07500e6065a764cec924013f3e081850e9f8f02f426e4fc18c66175a7d4c5751d023eda7d1c25f0bb93e5e2bf834125613e46175830e995f16246574f878b124ac27bec6130c1e3de625e842a9ee315fc35b4f69880a487a7afc5890d8d3a8623184dc8d731394750462b8c561ae27aec62b244938162718e049eb71f8c3f64d3b86fa34ec36f8cb49eb30114046440b8ada021c20584949eab42943574f53843217627a7c13b06e93d36180869f0d053ce62728ac89e673ffc8514f0785a63c1a63ac4e118e93cc62b8903e9d4b3a943554e5988ce3962797c2ed103640d2779c2491de53cb605c808c9e5748142824f278afe1b1a792c69f069e0cea78fc41b0c3a1abc41788070be53c6e17686970df12be63448af89e2f07141dc4e0d90021f9c3ed869109c215fc7064f0b8416176271dc4e11c76406a758ceb11f7d32c61a58cb09e0f06fc1dc4f0386a61ae277fc2ed061d33262b2838319910fa61f486829dfb0df490d4efb86fa3c62779c6a519613bc60768e3e9dd30bb47744e3fa40e38fa777c0ed240e3852774c20b061d3b4627b81590aad3b2633f8cf89b8703b46e14ec78d461b52761c223055532d665a86d49d6700844bb4eb185da426a755d1a523423302754c0ed204d136607684d89d4f405c8194ea590521fac7db4e159c2a1aba751d0370d613a862c4853e9d370e1c90d4e99838a3a5626485b29d1f1b6c69a4e8d8042262a745c021130d250e01089429d0b04f48c64e818fd646e273ec13b231939ee01381629cef0e3c0458d8c9ceb429c3574e738cf20c3a738c1d1016d39be2b8882910621f5440091a89cd31fbc42186c69ccf1a8c36c4e659fea40dc8514e5f8d42185272dc1ff0bb1396634390fd1c2536de30c8e191b6e210272bc3ed1b31395630c92369c9b187c3554e4b8806487a722c1b701ae057271fc6af1a6320a43bf87d51a6138ee90184fe9c73082c71bc3ed0bb938d67db9011206538b624a8e2981821372712c6270c1938861058e1fa1361ac270ec6270bad385e3118e169c37188c2eb4d8d85c6363270cc68f0c821b1a70bc69d0c19385696688289c27138c9144e0d89fa147421b85ae9bf3138c6fc917e9c0b48a46fcd01109f91fee80787fa9bef1e043f64dc989c237226fac83b0a0934ee36f8d3a9be316cc7fe86b09bdb463480e90989bc703b4819432b81da071419590329bbb044c28f46298c52183a6ecc4030bb9372e31385d89b931a2c82047a18f4240ca6e2ce051f7d370e3c2901a9b7f10346dcc22d0bb936de41590a29b6b29dc0768c689b3f06c405b4d9d8f02406a6cdc5eb0d6d366611185dc9b2b0d3419c4d91804223326c7c2230bb1363611182b09acf00844364d61804225b26acc1c502e134fe31686109a73118c69c4d3b8c6a1b5a69cc4590c2134d634d86d49a6340bc27f4d2f8376049a696c05723cd34a625491609a4f0b048a64d23897a455a68dc49f21e11d663458758998b00ec6624d178ac648ba68ac4e52325344e2508834904700c44114ccf8aca333a2d2c4990b4914060dc85009a1706e42e341cf8176073a66ac03919a9341e2b892aa9a030d5c8cf482180aa208267cc37d06e933ce36f924e8e2f06e438b4cf1871647fa4edc10113b533b60dc8fc099cb1b6c80a4ce1859a3f3a66fc5f10dd5333e0a88558999305442ab868106f13306036806f231932fe25f8cbd859e02da65dc4bb22e932d633f837299671bfc7e14cad8c6232b2658c301067532be34886c6995b0d8c7fd4cab8e3e000400691da93871a94309485b8d020cfa42cd05100c5209617d837f06e91f1e14691008dd7459c375479f8dba1b523b1c04b02211d6627085208e2f037c926470383de0b0411b46fb89de155a1adc1b906b51ade3438fc70d8d170e1ef91168b4b0f4c23545538bfa495228cc0df0aa6058a283c04308860fd2280c4b70aa21692261c4730c6d10660fe824e882f0a0415543bf83b60e2436f83c6839f0a740a1c0490119047603680cd034a416203ec5f124b5008602d802110b6050c03e811d039e04dc67141cf886a02bc04e84dd087e016c09b8e72823b01f402d802110b6050c08e843500ba073c019843f077e49947428d9b0a3233521dfc435015e027426e8441087e016c02e80510a023a14759848104c63ac4748807109420adc84387050342200a148c5710331073e010805b00fa216c9568cf31f52130c1318ce90cd22772049c7a708d1))))) (q (q (q (ReplayFast.packedGroup 6 0x17848b44e8391ae145435486170882233446b88f50afe14ac75988d29c4f1a1402f805d1b36238c35288c11bf6145471386170c22392631f82bc9c4f016c75a862d1b21366e2f88d9a9bf70cb48c98fc2877f1c041df88ef11ae0d7c34d85298afe23d21dfc3bf0a5237ec72486a3123626ec4d183b50d0a017c02e805b1e0a3a0c29b8117086a389c7a04f0589c20d8474490330fa6402c19685209d13016c07180ed0272076c4444e2780be01746928135026e389c78280ed01de37ce0e3908b00c50efe2948dfb13763ec47248517077d178e2f18e8908c6118480143bf86c2268c02d801f002e0efc444811101da37ca7d8c5291bf626ec3808e490d46246c4d18fb10ffa0bb42d8926d0fba1e1418881bf00b64302936c1bf00b640cc860c0e31d6d421e9808d2a9f63016c3ea903301c603b444481db1d6f0d8409c4e498a5237ec4dd89a309c21c0442e83b50d0a02bc055805d00a2007c00b85a713f6256472489cf0a6e10d475984611f621b1c1628cdb0ffa1ffc3ea87eb0fc640cc84392290a3e147407781a509423adc40a8d2a9f63016c41f88430faa1fac4009033210e16c407180ed027606fc4448139071215c48604eb78d0a1b1c19685f112361a944f54e498e0214a46fd89fb12b202bc05585a71376268c270885d076a1a1433e805b00a2007c00b85371d66118475b86c719b61ff43ea903301c603b444481db235e24ec09c83a5069a246a66dc2c50b5e16c424f81a10e42200c3aa8705038e0594076811119b64c047244eb780b620fc42187d5100240cc2d880e301da06fc09c8889069a46bc48d83a512753ace02f8eb3107e210c3ea880109fa4c142d74eb38d0a017c02e805b0d8e18fc3088d950d4d37ee1af869b1f621b8c4f2867d0ac626ba4f2c701255615fc2bc89aa8a531c04010897706be1a6c29489e192de15fc4c549d98ac226be487855692ef0084295898692b327ec2bf89ba921f02ac00f923b0d820e240ad48b1920e15fc48f485781da1412380c9af10ae2764380890f004225dc31688b08e031c0405780ab13c227942d3832d12b1278602e885713b2017c01089770c5a270e326861092b31c044ca8361073a25624cac05f00ba3d0428b8f4690af3acc4f0868b1386215c01086ad12ee20a43ea85d707da10147fc899493bb089c13548579d66215c4f049c380423ada42bc61913b91c0675989e10d161abc413900b10ae185c01089770e0214ac4ca87590bd62764458890f13860d844ac839d13ca33de350926c9387215c3808eb313c21a2c3578827201600844bb852b132a1d642f584e10a3e129c02d8ceb05821baa46fc61724d922c602f805d1385215e01089770e023acc4f0868b00b61aac413900b0a56265427087591d6e215c4588e9e90af33dc01089770a56265475989e10d56209c42b805b00a23adc74f835d026a07e446f8dfb1e5e00cc07383dd25253ade319897699ef00844bb805b0c6633da193ceb70d9e3ad4193851110351c0602e805b1cfe3acc4f0868b06a20d74487870111bd4c1e2b086c08e030bb438083309d6714d4759519187024642982c3ed098211926c6c3871b194c0e36f92eea523022c94852a3871a4a8a921c5652485105e1c08416829f15940a752c586fe4b12933c05724cd41a602a9068a2db06848b651f9833e47e2980c44523b700dc03147678ece1c2c8738005047141b6836843f1fda205c008800323b5195e35086570da54bfe2eb8f53080d4bf60768ff4a5f70e2c36052f98d1640d297bc5990b9d4bd60609090a07b40f4804d0091fe9220e36e8882a5e70f14978c2cb23c94bbe1be83c6a5db18e46708614a5d701cc03c8492906b128c29e8834a5d319f433f80e0a5cf10242eb52e586a2498a971c21904820c0c10452e18482082296fc73d0e0d181e3038682a5bb00b40a6902e96732c9c20a8b38a5b301d403b83789cf739ec14452c380f24b0a96bc4b10b4d4b4e33e8f7ca4cb3f8c308414f829e4992968c5a70ab14b3e16382cb0c714b361638288a593013c2eb52c7807a01fa962c2fb06394b0e1f0802ca3f3032408d51dd813e47e263ad1dd18ea316295fc39716ad0cfe19f80db0d054ab621e84491a8503ee07d802ca4c30bf417f802c9a6f0c0c69b4f77a4c218e269bc305005933a669b851719d13a4e74985171eed0af634382bc8ce319c427e52ab93ca274c2ba89bea54f13942c4903083a306640cb81d102c53e463bf8f90a42f022c90b52a382020c8a950c68106752d6e1cb839d16b532ae02c8caaa5372eb41d28b6697872f0c2c48bc4a533034c06a86829ce3037c34141d983b239c2948c57109254a161aa833a926724cc2bf892ca507483c85152618c7612e41119260a4cb13dc2ab5261871e176415586270b7d497e2f786f8a4b70a04929c38f0116088c157524d8d0e1a345d4489f8042227a921c1510ab548c633286f6a45f082c13252258ad60e0c881522187be10ba90fc4e309c231ca90dc6e50a95481610e831aa3ff138c2708c06a13f1a4484f86c6a1431a442c484e521421b1a8fcc0a30b51479e1c1814906e93ce62718f38a3bb138c2728c50a373136c26a80b6a3531f4c27f51a187f6143a84fd09f0a3d3d3e41487eb1e9e15028cfc361078d464e910882690170bb4349880aa307038c81950458cca0aec8224f2f8d1a) (ReplayFast.packedGroup 6 0x24a41c1837502760544857899093670ee44d7c2d304c924d635788290faa40cc90982ed1209243e3fa870101d21a144a1890f126714ac4a4490f92861abc418880110521f5443cc05f10a33fe42d783ed098218cc232484b909a209c80588290faa0174028852b129240cc2708ff901ce147c28e83d1065a3a0c69547f58e0203a43fa86850d5e20c440088290fd619fc4a78907205221d4276898d072624b41c183750276054481289aa8feb1a1438086af1062200401080e90cfa02bc05586a30802253c2d3896f057a0e5c814863f125a21d429591af131a18dc72c89aa88031a8c4df43bf87060dd2193c05b022f3a741968f4681d3100408b80e90a563a32074c11701d20efc380868500421abc15e8831100214ac2d7865d1301045e20080e9064e1c041df81170b221aa402f805d0d4e1fd46b0884b05791fd635486a700be01743fa8021057a25bc425c63f1a7d1fd635486a70bc20ed434286af09c220a441388310faa3f1480588011c1a40cc7fc92b10a3a16c407683d1034212a43fa41178d520ed434289bf134e13842c886a71d1a247c2f084350d5e3d54414882710621f54805880120663fe428f851d0b5e03b41e8811709361fd60e3905f08451ba62b18556880302bc05586df08021684374867d0df311d48bb46e98a92243a200c3bf0e020c9c36f80e90cfa100437486f90aca26ba37cc6e90d0a1abc41888010cfa02ac00f815b0aae15842d881bf003e005c088805b1d6d1ba634286a30d5e20a43f5809d002e1be41c38389011a1ba4483890b11f221943dac13d215d1ba601086850d5e20c440085b10156007c0b1882720160ed41768eb1242600fc0d087b510f221d4272851f065a1ba23dac05d00b6059c0b68d8a8f37017c6ad85f11ad51be636f86850d5e20c440085b1037e467a374c05d1a563b2c0318167216d100607483bf0d0a1c043578831100216c40df83db86c24c0a074c3270e020efc1ed84010df21a1435086af10521f543bf85750dbe15cc07489c70dd224d44ec909913321e1e10586748dd31a8c35089130cfa1ed48d7856111022664289c0ed203503a634286a30d5e20a43c7877f0a26145c2ba86df0ae61e1c3cd80e90fea2764482892905da04547fa9099007e1ba23fac0210fe903a601080e90feb25cc295899081d31dfc35186850cfa46bc3da8561120a21c41768115203603a437447b58dbe48ea3cdc85510a233042b0923b10951e1e3ea878f0cfa40cc06780ed0f361e1c42a87b1908a33048d7884a8f37242c4328565200d1e1e077868505da1ba6010805f00a20d844ca8d430466018c40d87050ba21ba237cc6a30d421c04342805d00b6214c4d9890700421abc41488310efe1f5440084ed131a0d8406786f90b6606fc09c930301c63fd449646f9835a046c7f6870b093a1ecc11a85e5a1863482067c0cf019213fa276c0210a5625ba200c3270e020efc20089bf00422784276893305de1a1402d921301c60f7443a81db02720e941a6890689db1c0401089e1080227942b98327077e1a1433e91af10ea164445882ed07ba484a200c7010afe0efc4f283270cfa00847e189e110521dfc3ea84ed127e42647fa820b01c6179444685650802269c33ace371ff113b61df87011f8620a43ea802113c215fc4f28573064e19f48d7888d0bca40cc27645e581da13b629589a687b70d841ed44018802143a1edc4ed077e1c047e188290faa0f6c01089e10afe0c9c2f1c52b00b6269c81980e301da04e40ed888c89db0efc19383db09da241c2c8c34d24c513b64df89e50ae61c04342867d004227843578829074a1dfc49991af10ea406c1eec0ed0a5626321edc327077e0f743518907004225bc17686a113661b7c3618573076a1a1402f805b0d5e20a441788270efe201c3c386d7066218fc11a823307b6378c2f185e50c663aba1edc1af0042214c02886750bc6129c1ed84210f621ed43cd87f5075e16447fa909909da00fc37645e38d0a17cc30c89b687bb1a8c3508573064e1c041df86850aea15f42f18913138e0bb47e188270f0e0cc41ee84e11b8226621eec2c12016008429081f90df20f7483245e38e0215d41df8573064e1a1471386af104e1e1c80585210bc60bb41988de38bde3cba2f1c6850d461abc413900b0a42106c41487d5121624046f185e30d0a497a2f1c05d00b6178c37c4de38dbe1a8c33e82ef11f20df48d788650d8215846f189049c4f017c02d851106c23a5a6e0c6df13b319f44ec43278e0219f446b8e270dbe37042b9857511b60c9c27089d911a50c9e46b8dc11c4e0efc6c885730dbe1a143578829105e209c40387871d6a0c9c35188c10d42238c34283310cee1b5c31f85f50c3223a2193d00b0d0a148435188c10d42238c02d85f10bde17ac1934eb58d4623042b9832d06c226526e0c3bf11ae1a146e08d911f8614ac41388d320163ace270851c9b831a141df870111ae389c3508dc1119a1abc418880110521f5402d852b11a640cc2d880e3037e3ada741c829104e1f547fc803700c61c1437482f70ba61be2193c633064d389e38088d7015e02ac2d388f50afe389c02e805f1eae016c7568f8b065a0d344604e278e02235c47a857f015e02ac2d383bf0d52017402d8e271a563a1c7418f610d6e12a402e805b1d0e34ac46b8d91132a11841a68f510d4e)) (q (ReplayFast.packedGroup 6 0x4d407489fb01e60cb44ca41158e0210044ac40cf8e02033c0108115023a0d7a08ac9fb06c225941ce8cfe81e71384348805f00ba016c28f909f19ea3a1c75687e1095217c43ea91691ff1033e380805b027206fc040895911de033c074c9771345033e02e805b0b621ff43ea90331d12259419c851081031c04200835e808703a4380808106620d7c47784e9019e1a8c745891b09da14ac4d18043037e16c433a87fc80870d7c342870101e61a844f586a31d16246c29589a309c2107420f843510ba017402885db25aa070c33a87e10ffa16bc2f7851f022a010a2f7c35f0d46246c42e867f015e02ac02e8051072624ec1cc83830d96200c1ba89cf0b421c1409d8d2b260243c2021c2ed046a08cc2f790590cf6207c02191a28d9719fc0a883be8ceb1dfc3ea87871dfd176e27082ed0b621ff43ff877f0faa1f8c77f83111ff2147c2738043065a1b2c68444ed81020cc41af8e8b0a560204198835f1d1613a4380868500be268c270851d0fc21f8c3ea87ff10a1033e27480e9010203cc198835f10ba1c04342805113f6033c27689a30a6e138421a851d0fce1f8c42187ff0d8e16bc1cf83a10aaf197424f90d4819f0204198835f1d1614ac274833106be020407480f3015e02ac2d380cf0a221a944f5841f064a017402d8e8713f623bc42e89a3073e0e8419c81351c56039c83445118a2227ea067c4e906620d7c04089fb01d203cc477870109da268c0678511873a246a067c4e110ba1a1402883250d4a27ac20e85f10bde1b1c84f883f10861f5440d88012066033c17885b101de1bca276c08106620d7c4bb44e981020cc41af89ba86630204380833109d226ea198c4ed01021c044ac86a311de03a407986a113d615d44e785730d0a19f42ab85db0a2e144420e891b05da3a2c21a885d0e02017402d80510a5604dc09a89a30cea0cc46f78ce70f12039c07786cb9036174c94946759d1610d448d885d00b60144119867519c637ac07380ef252519d648d867525a9176e04088ef01d203cc33e8e8b0a56268c48d8701026e04d42ed8675a35e0e4c49d45db80be4b5444480ed1c1d155e48d8e8b00be017402d85571d2e0cb47a0455780ba016c28b8e7f0bd618cc74f44ed8e0213a634d84018042047629a89e081e71c044b2835f0d3625a42bf894e810303a404088c901e61c04342894f0afe25a435188fd12863ac410586af10521f5433a8932810303cc380868501021abc414877f0faa047420084e90aea241c77f84ed04162634294ce37082913a608e80f30e02020401084010d0a1abc41987a510521f543bf805f00b601444d5890b12e621542c0857d05da3bfc909820b01c613a429589911ff20fb429483b70732200c38290c30bb514a6010897300ba356c1dc44e980ba016c09c81bf1365100635189e4823b158c380808101e615cc33e8557027613a40d181c5080204741c986a6823b1c04079857d01021a1433e85730aae04ec27481a3038a1004176921301c61abc414877f1dfe00fc10581bf0e8e1e3c08e87d50042017c02d8051027214a4436852b10e23fe41f683b70732200c38280630bb733a413185da8a531c0434286af105219f42b987470f1e04748d781bf0d0a1c04176921301c6016c09c857d0d5e20a43bf8eff007e082c0d187eb0faa008433f805f00a20edc1cc839310062494382852b00c6271c6748ff904c61b2a200c7010cfa15cc34286af10521d1c3c7811d0efe008402884010afa15fc39392e510ca14a48d7852b11f2241449a82ef21320e548c684e101ce03bc83f81f11036174437744018802241a274c0f309d20202200c67d08020e5c353472793c21a8c48046a790ea46bc4964529923e1a8448944e98d0a1c0435788330f4a0ee441888010b6619a434287010d5e20cc3d283b9106220042d98051057206bc24e867d0ae620a43a3878f023a008486a411da3121ec2040c0f30ae61c0433e8051108e04746c888c1086a3efc414883110661d1c40087a511ae16042ba857d11b60e641c988c5235e21840e285b30e3a1c4c274813b230e356401c90d510fa0202274c67f0cfa155c35f8374823b1a8c29488d681e74b9405787f5015603cc35085a70e021a1435788311002243c81480210cfe19f408e8901123e21942958397120a23e42708383235e3d3c485411d921e03cc35087010d0a1abc41888010fea20a43ea802100be0e744c5852b134e3fe42d783ed098218b423240f38e021a1435788311002243c81487f5104e402c414877f00421aa408e8d91120225ec42782ed1dfe484c273839b1f3203ca273c0c909d2147a079c03f0042017c02e805101e61c9c396870b00c61a9c28e8d2509ce47aa353c41f24f1047638086850d5e20c440087f510521f5408e88790a56234a08ec6a90fea1a9c38086850d5e20c440088290faa017c295811d10a2266208ec7010d0a1fd43578831100214ac41487d500be04744288904823b1c0434287f5121e1abc41888010a5624d40718827201620a43ea877f00be017402d8eff007e35ac27085b11ff2039c2d7851f0a3a06fc0e183ed07a2130420f813908ca098c08e83b71e761b3c79785ed1e7904763f58051046a08cc08e902520b2400c42a4d6b8e021a143fa890f0d5e20c440090290a5620a43f5867f138e21c26adc2d313b318cc13449c78726) (ReplayFast.packedGroup 6 0x372a1bdc07900ee01d41bb837b0d7e1a042ad4da38ada10249754d9b8ad6440a052c0a9014a01e403a92d09b1b01cc03b86bd055d362e1be92d89ad7404c2a24d5ba42237f269fcdaf1d7205ac7044d35a3f6100c9754d2b82d636c2053c0a701360ba247ecda911f9349636d89e49a1305a40e44cff870e462a67ac07700ea0e041bb4cef8b721732674c9ed22961242673c21f2545338e01484f5109745dc425855484fb0e040ac827d208105660168159205d337e2078db899b7086c0b74ccf844605ba072c2f301ca0c42659c62d1fc532c6237863696df04b419e4a718aa23f723bac68d0eea3bfa536c281247d0aae1558a7094d729bc0768c60947302ec0cc4a21836a06c47644a139a6a3a3c672837d0dbe4bcc9814a098c9a18e21add17706b615524f8c64d19e527ae25f92f093cb1a7c78149e188ea333a4e9c4bf096e18da4e7c1b906e92726350864d0c1d271e029805500b233ba0e5c5ad039526fe02982b50e41218643090be936715e495849af8d1615d480049ab8abe15ac0ae499587a611a492b83f492ef3fe4270900c91b70a041bb837301ba342c31d48c992ee232446d4991868e45024bbc16d11b525660b681671b4524fe160823a926b19f4950493380de01b476c491f8952337a489c1a10e49243e257843091fb23f46bf48f591ea35d2485c6130cb123f670781691c0523d66ff81691c15236e6d981671b4d23260b58ebe8ef31d543bc48b1819a046a446c0cd028921f68f7828890f3067c6f94861a18a0b6242ac2b920a9114e22985c290a32b1431e8c44909f1a343458b6e909706e40ad484980de01b46d24099857602623b5cd791ae61dac6bb4847833e42ac08c481982d200ec03f48158c4617623fac4b507ca10ca3f9c7b70846004e006801320a5191e31e86468c8b12ac24f85ae8b0719142c186c68fcf042419147b199663fe23d6c20b1d611e6e24c84cc8f13089c2ec473da4c200b407b831c8e530dfc190458d8b1a051439e87f28e4f20642f946fb89ba11bc24943458e521aaa155ca390df620a43bf82ab06c618c49349223144219fc7fb85d91dd2284a155c2ab14da28e451683450c7a28241718416868b088c39342ab94721bec414877f074a28841a28a132132082c5368789055618f41c38a088f1319046e58a6a855728e437d88290efe0e945108345142642641058a6d05de29bc1a588271f8a1f543c792b10ae618f450482e31b1a0f2c155827106da04ec2ee816f07da12045278559082a298a1a2c385044e0d12396c4790aa91bee53686fb0e4f18f450446fb85c60e1c11182ab04ce29bc85186f38c2e1762133d16706c618c49348fb904cd1ba61a69056868b0d148a046a7809e4b0a33dd2b9205919d629e8ec4831306c403a80c120e1061e0c481868bdf05ec0ae45e380a620522edc6032279155e01980cb02ce051496f80628a2301dc16680b689db12841ec842089d3032c0ce8144883f035c6854401835a444a1eecf0f1e1a145c73543438c66363a198c5610df50c9e169922e838706fc86485b0823b1f543dd41158dbe0e248aa40f3a4123fd2074d0a51f85033e3458ec0810303a438080af0156169c04080cf11ea3f0c413857f057a0b146c888471062200480588290faa1a2c02e80510a56234c27090331ff23d542d7851f0a3a139c0cf849b20fe41a43848dfb210d03a60678081015e02ac2d3870101d203cc08a8135026e0d44458811d123d04563808351004222c448f890112260af431f8114823b3924010805d00b615fc15e81c31d0e3c24695811d1c55070e02f805b0be21e6c7908ead1ca20476410803310b103ce04080cf01d21c047e18021015e02ac2d380f30afe0e7415e863f0d160d844a1884b13e2045602f805d1a7d03ce04080cf01d200844c581350a5604dc4d3836112d203cc1c9893e81e71c047e188290faa40cc076888d01de3fe4270882720160084345836924fa27944e9851d1eaa447c1e881910e7e1eb41fa40e98e023f0c41487d5004202bc05585a701e60454074811c822b03cc3808fc310521f5401080af0156169c08a811d8bc6262a08ac02100be017402d857f057a3e2c7a3863f1b360ce44898d3f120103ce3808fc3104e1a2c05780ab0b4e017c02e805b00a2498c07988b11092247c47e82bd1d3a3e2c7a382c509520e8428a8d9b03f24122079c7011f8620a43bf868b00ba016c17680e912d23bfc909820b01c604e40df89af1ce903a602e857f064d033e040804311ae033c07180e9137e1a1c02e902d1d8220a4496877f196249ca067c0430102235c06780e9937e253c010896f015e02ac2d3852b131a3bc4074805d00b60e74483839706861a0435340e9937e1c0481688311002214c02889e50b620af42d781a1058a155a067c0430102235c010896f10a626fc38080af0156169c028801f002e0ed4074852b019e26344d5902d057a20a441887d5100210541f68cda81d300844b789bf015e02ac2d389e5019f1a1c295898d01d2033c26f86af10521f544e440e98d0e016c30b86ab10521f5406784df09fe0f7443a856503b60e2409c8193069a054448383a51259033e37480cf120e0e9471f83dd0d4d033e055805d00b6007c1a68cb10272076c0ad4081819e02044dd40cf815e02ac2d3805d00b6033c09a811506be03a419c891a81d3))) (q (q (ReplayFast.packedGroup 6 0x10b62168d889cb3425c6c34d298e7e1d940fb8859865a08da416c6cf0d05182e30586828f8f09546b947999952110486147779a523d3c15c8d78885b00a43048f0c823f047c7f784ec8487009c02b8e830bc210b41218d74885b06ac0f682c3085a01bc6bb81ff1ae632a411cc23920b61c1485f442d8586127c0f6905287631b0c6b8819f064a026c6bc8057018a35ec78483b707621e6438482531ea10cd62f08609102235fa08dc49f058a41fa032c2cb2121015e6548065066a360c02b8d7f016611147904065866a360c032849d1b0a1ddc65440659952046c6ba806500da00040048d6f036e35b442c915c80cb046c6ba82c1085a046c6ba819b00c910b665485e100ae35fc0cd80b31cb220b421689ed07be36046be80710f8d396608d8d29858235d2416c0571afe046c6ba819b08ba11546c38d7d1a5200dc6c485e30fe701bc0388e591aed1f1e01b85e280af0cd46c187c71ada06cc6b8849b036e35bc036819b023635d402b82c110061f2c0dd8d850b5a32a421f84ca8f8f0cd46c1849b023635d40cd87c70a2e36140dc8d6f239e0b04196806d20d11f1e19a8d830f8e35c424d906d19511f1e19a8d830936046c6ba81b1036a35bc6c2851710590cd619a8ca88aa7129c2a98d7e8ecf00dc83145538956128c6c485531b010cd63e38d87066a3c0a2a9c3e50aa50cd63f98d6d036635c43e38d87033602cc04f83b7066a07342d58ea0866b1fcc6b681b71ade01b40dd8d85023635d4160805703361d3c3aa88030ece129c2f083351afd3ae68698d708fe7046c6ba819b25951f1e3e3811b1aea066c75c8d7f0bd6110416087f29d733ae46c087771b0a1f1c0598ff7212e3c827fbc071023635d43848d2c9d73116475c4d29858634a275cc3e5016610aa3e3c7771b0a128c6c087c7088e378a3e3cfb11b121ddc6c284a71afe1f1c38284a31b02018c01b8de28eef046c6ba819b0eed1f1e82d8097023635d43e385e120ce08ec6bb8eb91f970cb46b64eb9837636142518e598c6a36023e3c11b1aea066c19a8d850eef06ec9658d6c8ed71fd46c0433589463604146c45913d9046e7b09001033635ec12d82531952361c6b980531cb23fdc3868d850ef60ae48f48d81023635b40d98d71076e1f1c7978d770c6a362208dcd7b057232a472c870d0ef6096c6c38ff71b0a1c24029833504a635cc800873b0e5e3ae43b58d891ae206c408d91cf05b232e41468d7f1f9635da08dc19b036606c43bb8d6d1ade473c1cc8393023601b40a3858720fd40063828e5919513cbe15d8f2e9cb339646c38ffd84aa3d4272cc0b3212e430c6be844122ea35fa19ace0f066a35ca3bbc1b303621dda19acca9006a0c946bd825b066a361c6b690770ed639646b747778eee35b27fbc1bb036a35b43b58d709f6312a424f84a51afe360c6c08fab88b23f8a7ccc51708493cf623190d29d7332a41628f3d1ae206c40da8d6f1b0a12ac75c4f619e9e35e279ec76b195738246c3476b9e9e1daa3bbd05d1add1dae3bb8d891952066c05980b11af20ae41db8f57064a3cf483a86c30f3a1dec1d6910106d20a2c67086591aee18241b58d7f0ed635bc65581b91b093d5e65483b70572383c6b9803510c20a346bb8fcb1f7235fc2f0863522e236023bbcca91e9e35e433188370eee383c3848f51a17e35ca7a7c2571af53cf61db90ff076132ae0cd84410a2e129c65582b904a235e2797c66305b93ae6036819b1d7242ea790d1751af93c3e8298cd79006001466b4f0d897a10ca75cc0351d713c2615c82c51af2362406184b321c53c1624c83d308d13c0e6bc8ed984c635ea11ec435088e10b41ef8d7c801f06ac02a832d1db241fc8448765001e08f276cc00900163eaa765c66521a93b262d581cc9d7f145c7414e0b834635c47058ca89d7335ec1298d729d6f0da40b2815a9d6b068415c88029d5f01bc15f907e9d5b126c24c849d093e35fc6c08d851b1220243fa4e9fa17a471a74bcd7b066a35b2705ce6b006a018c38287af1c16362425f84b91b0a360427685171d1b04b46b64e89851a35da743d1d9195239ac8ac4e83824e35b2735c43f195139660d88d709ca33f8c6bf4e4980de443271bc23b2086416c0008cd69c5732a4713c2c3087e247a6f1c47b1af934a62f4893f1bc5107e2f082b7127e019424d849f093a35fc6c48d85101235c44098d6d0376107a49fc0010016453a404c05f23fa194487a8808901f01c424c8064901317f46c38d83195211243048d750bc206d420f8d6d19760cb46be893f209e425a20fc5e1083e0c9449f905b21c9191e8618ca8883f049c92380d90c09058e0cd81a7035635bc6b68551083e035c0b181df24921b3428046219c0635b216dc665057634a416d85e70936188440786468c4319942f3843d10121882694c2bb1a521dca705cd79057610fc48f8d751c16383e1298d7a9c1735e47058d87087e0aec6b9803500c61c14694c7c11a51382e15d843f123e35d4704c25b1af5380e0978d7a9c0317ec3414dff88ae154a464c8c91c01106620c826e9bfb15c42464dfba20a1e6a6f7c045022137ae02681109bc70b0c0324145834a3fb43a087550236450c0a24011802210826e0c0dd02b536e61ce92be981f2e245e7839318092f5e5eb8b930726303a6d8c4e50a3936be299822e9b5304047fe4da5844e) (ReplayFast.packedGroup 6 0x1c8c3b88274880335e425a8d810976361425e8d89035e32a41d6c44900a601c415d84971d9508e665d823913e635f43fa845d006e36046c38f4f1af219ac6fd4239886a112411c8d86865f0da41d642398c0627ca097c3510785025e6c382531af235ec12d8d7504c232a46b98035056e10046b884b3012e0cbc6bf823900c61c14846812f04ea35b46bb8839085b18d40388d80865f17f489e85dc84730adc11c841b025e35b441c90bf00120cba11cc1ef056e08e204bc0971b0a004c0978d6c880303042598f3c87630f7c6ff42539db2361a0b1cd71026e35ea070c1a323d1025e2538d7f08b6154a032c0c300c9004e6548013012a017403ed2cb1ae9004e8fe805700260b2c87b40139ae232a46bc800f092e015c05b88131aea004c1d885b9092e015c2d34013876e32a404b8f571c1e361c6b985ff10c23ee4744400f85a2204c6ba4007885a35fc03e8d6f01ba037c00384a9094e128424d8d891b0a36046c186830d9e16e428040079c0635b43bb80c7003e008c02b80e11b0a094c00780071b121fcc25f80b7002647640b14013800e36243f982531c0635b43bb80c70026058e4f48d70802710b46bf8e6b1952004c3dc870f2185004e2168d7f1cd6008c00f80071b1203846c28ca91c0635b43bb805504a6003c3f9871f00ae12fc05b84ed02c63602003c42d1afe001c6ba85f101c2361400782531c0635b43bb801f0046004c0cf8d7121ea32a47138d82801f094c0038d75085a35fc7018d6d0eee10046c485f1001d100612980071aea380c6b68777018e0b3c6bb81ab065a43ba129ce031ada06ac2168d7f1c0635b40038d7500aa1ddc19682531b121fcc83f87090eca100420d84339e0632a2200c777000e410c6ba425384a6001c6ba842d1afe1ddc2f89043085a35fc0038d750be218fc0708d8500fa35bc00f802300ae01c40878d81096e154405b8e5f23b9094e0038d7501c2361403e8d6f085a35fc02b80b504a601bc0388d771b020b3c2a88d890b5217c472f810e84a7001c6ba8e031ada01543bb907f0eca094c6c482cf208e35da129c42d1afe1ddc2f8823a800f03846c28007059a35dc0378777059235e47018d6d00aa06ac39287c90802200c3a780b500ae094c6b883b703563b242d0440180fa35bc2168d7f0a7215446898d8084a7001c1668d7700de1ddc7018d6d00aa06ac39287c9016a03846c2807d1ade10b46bf85bd084e3f746c085391a25001e654842d1afe380c6b682530eee031c01384010356001a213c4b714e110062168d7f087e03846c2807d1ade015c03880011b02018c25b85510e1e16843e885ab0995001e02a90690e4a42ec19287b9000e093c2f0881084a703846c2807d1ade10b46bf8e031ada01543bb801f0046015c6c190f5096235c40cf85b90b4214e42a88d8100e20f6438e87c308d50386219842d1afe031c7018d6d04a6100439c87b90e6603846ba81ad0a2e01f46b780dd00aa1ddc01390891d5e00346bb8427059a17843f9824f1b120cf435186c5138110ce129842d1afe031c7018d6d08021ce43dc80e11aea06b428b877708661084006908884a703846ba8e031ada06b42168d7f0a2e1ddc1928d7b04a610cc6548d73006a018c3878f090bc61ee42f0929c8867096c6c384411951051e2f8801281c3380c6b681ad085a35fc28b8777002617c46c487f31c0635b43bb81ad085a35fc28b80c70f65004e3db8013084d01f60a3807d1b1203846ba8e031ada0694036842d1afe1ddc063801f0046015c1658433016e030c6c1849b065a41a2219c07d1b12380c6b681a500da10b46bf80550eee125c25c84bf09661c946c08d851b061ee41ec85171cd610820a3ce031ada03846ba832d1af2051c0708d750c1610b46bf8e031ada007c0118057092e126c05b91d91952204c6b8414780fa36240708d751c0635b40d2842d1afe1ddc0638057059e35dc196836b1a52182c0a384a7093614e46c28d830caa16e4847407d885a35fc25480e11aea380c6b681a500da01543bb8723209601f466b8ca881c304ec21980e11c0635b40d2806d085a35fc3bb87991b1235ec12d8d871952179c3784cab896216e42d0479980da380c6b681a50eee015409d843301c21c847f680c7004e0b441278325023103862168d7f1c0635b400f8023004e015c24b84a9094e126c6c48d851b060b4497a90f7049e02dc18280e1195213dc1d891dc886710cc655460b9c0635b403681a5018e1ddc8344433827610b46bf8e031ada007c01180570c2e10cc168860b092e126c05b8d8323b21e640618d710e0a35e4397905d064a3d5a305c5e11c0635b40d2806d085a35fc3bb86f1195110ce974860c885b380c6b680550eee396421985e1085a3a846ba86090c0636246c3860b1ade01b40d287230ef61fdc7a78d790cc63cbc1ce864a8c17037406f860a9d4339647018fca885b39647018d6d1d42360c216832d1ae93a860148497229110ce0148ea108653c263bb8fb91aee01bc2f14ea1895e360c7018d6d00aa125c25d8d85035a1ddc25a8d8100e2200c3828029085e11546be93011951396672c84bb1b0a380c6b68497035a031c3bb84b51b0201c48344e59805210ac7508fed0e1632a422a845d1cb235f22edc5db1b0d10b624f842c9e07018c00282369d43380c6b680c703560462741cf4f1ae9)) (q (ReplayFast.packedGroup 6 0x1cbc3aa83691b0a205c0e6857f075d003e7018d6d0356000c04e8ca9000e0c940078d7500ce01bc03880091aee360410180971afa1a9c04c8d72823f16f421340998232414485f409780ce002400083251c0635b40d580031952025c6bc80c31b0611148f88062812f019c0368d6f00120c947018d6d0356000c654800700ae025c8ec8d71076e0464856873702ca1e741974097864a380c6b692b519521c149804067864a380c6b681ab1952014c401907f0e0a1d3c399809700ce4c046be40979c0635b40d580031952014c00380571b0647640618d711af241741db916d1ade3adc0e340679c0635b40d58ca900a6000c40187050146027404d800709823d3c0628d7b06660cdc0338d73006a3a1c2f18d7f0892176a033c1fd1d3d003e7018d6d03564b2c6544005806e4c0422285e30e0a002c82d82368007019c6bf8099000612ec2358d848007026400181ab1ad9000e04b8d83001e019c6bf823d000635d415b8ca9000e015c0938325023e1c1482d8237047600142f087f5221236042128d7c823f025c6c180671afe32a498090c31afa10d41ef842a8133025c6c1800f00ce35fc11e80031aea0adc65480991afa00dc22285e3127e01c42f0876a813302646bb8077001e019c6bf805f047a000c6ba82b71952014c02b83df023e41fc0388d81096a02dc1678d89028e178449f84351fc5051e0338d7f00e2360425a80031aea44f408785e91b0d047e0338d7f023e10ac11e80031aea0adc654805300ce35fc25a8d81097636148f48773012e360c25e8d890cca20dc0b14099812e360c00780671afe08f40018d75056e32a4029806f03ee39248f6907f0bc21dc43fb8709260235f41ef811f24aa3624332809904ee0e5c324411f9952025c6c18709260235f403384551afd025e00780671afe017c11e80031aea0adc654805300ae12bc0a3809723fa02dc1678d7700de047c83f8e490e12178484b859f1af9051e13a83ad028e3604038828d047a000c6ba82b7028e36040388ca900a6003c0338d7f0bc2167c3b38d7c851b003c11e80031aea0adc65480531e1d09d603384591afd051e0338d7f051a000c69c80671ca1003e7018d6d092e019c6bf805f047a32a402b8fb11b12051c6c2849d0946360c6c0845920e6003c75c41479f6236247018d6d00ce35fc65d8d7d028e360c22c8013101247820a3cca9012a019c6bf823d000635d424c84451b02107c3fa406780ce0254701814680cf000c6ba80671b0609d4654823d056e0b6c3758435075b06846b8812d1ada06b42e08d8485b7000c6ba80671b0609d411e82b71952001c02b8147024e0c9471b42758be217ac04b8d88828f019c6c1823d000635d415b8ca91ada35ec13a85e1028e362404b860b094e361409b8012828f32a411e80031aea35b40338d83056e247c2548147086a145c6778d8484eb08f40018d75056e32a402982751b1217c4254810f1e1d09d60338d83047a000c6ba82b71952025c2f5883d1b0218d46bb906720b61c1484b8de280cf104411e80031aea0adc65480571c4e108421f849b1b1209d46bb8077059e02dc02d8d6d035610b403342cd8a920572033c05300cd09d60018d7500de126c654843f047a0adc0298067023f06ac310400380060b346bb82d11b1208f47048d870cc6383c3b68d728007017402b80031b0641cc6c08275023e35fa13ac0031b06017402b84af04e9047e0018d8300ba015c08f8d85096209d68fe80b6823f000c6c1823d1952047c2208d87012e362423582bb1952014c8bd87051ff9047e25080710006360c02e823d1952047c6c380971b120aec0d785e3006a1f1a08fc23d1952015c8fe80b7096636242f382bb08d620f2001c05d047a0b4c65480571c12361c8fe8449016e0eb42008d7f05b6362413a84bf0972093c6c28d81064a06bc74b8517023e13b400187b90e1e094a1d6cca91b0e08f400380570bfe35fc30484bb096a36246c28d810492049c30183ac8bff17846548449047a0b6c6c484b90bfd180e0d68d6c885300dc2228dfa847b08f46bc4253887e018a11ec23d04a5109622283d30497018c049c0930e09090e3af870c847b3a0c11e91fd00ae17a42f58d891afe0b2c86f423d847a32a402e8d7500b607ec6b6423d8c06362430b8ca900ae08f41218d750c22191c38d8d7700de419c3b2905b0e0a430c65484471afa32ec7d88d2d1b09090e11e86031b1247f402b90e3048635fc12884251ae5090e24b82c923fa001c02b881d0852360c378802f1fce092c12146f199520b248fe8057103a360c224866123a2018a11ec23d1d0510966548441006a125c003805722e2018c6c08705096e1ebc6c284251f323a5c75f423d8c06362465480570586191c38d8d7720ce416c382823d1afe12a4305423d995208f46548063006e44246be4647858647f46548057016a125c3058d7f103a12ec25a8d831b0a360422481af101d182e22086ea8c0747f4654805700ca0b2c6c180b7089212f425c8d7f0bff360486b87b90e1e191a2a9c2bb20fd0cbe197815a8867126c21b90f8884335fc6ba82b700b2125c00380571c56362425c84bf1b02361403883d91cd611ac391880320fe412c382907d08423afc192843288d7068c0d68e8d1ae109d61698d890972360425f8d8500e2016424b81fd040635cc6bb82b51c16) (q (ReplayFast.packedGroup 6 0x407425c4e518d161a344834e49827a3a0271bc6370c760b3c43e4d5b9fc618da0fec1fd0bb134fe69f8d5a9b433bc46114d9f80ea367a69fcd3f02da059c6d04e2f90ae03b41894dab80d601c46d54d818b5a3602715c7310f560fd21a2c68b0689389e7de850e9c1f13945fd4dfb9bf61682705c6dd0cad38263418e0389ee13d40164dff974e306c1c98be29bf716a436e86d28c5f18bc86d4df193221882284c5091fc1378e3b18deb0bb9377631889e49b8307940624d9d89d24b7c8e44d899ef6145c7ba4d8784fe18e20d3c1ab034e06847304d8580c61fdc0198000997f01dc65f4d8380da42d26c0c49901c243725b9cb73173e106c5c54d7f813e02cc26e4c338af215d46194d7da41e1aaa6bdc0f5031d164e23b85929af3127c76545938abe164c2ac4d778da627ac36a472b8e5603c242ccdc110b202ac2b1881324c135d603782b520fd289e06184dc892312440a1848c84ef0e3c52f82770d2a004c53a4277944e09da6b9cff9023a112a13bcccf04ee14da513c38f14be333c52a8277148e0e1c51d8381145e1af41c98397144e29ec351924f0f3e15cc3268a750836395c4bb427787160e3c50b8403070228bc52f86bf0d7a17741059115053e015c84c827708ce299c3be914714dd35c613f92e09adf1a8c2ca879e8c2b11ac30a4d6da406482a69cc1b902bd34b63c887d7241534a615182a90bba120431d4d09827a463461a854499cf19cc93d4ce39b722f0266bc6d5100232f62b99028995319dc2f94c3588ce2e4e138863a96d3185c6c745298d6214a44144af1a41e1ac2294c7d50a5129c610586f29433132430f8df093d324dc2ee49bf80e60ab24d5c029003a04420b8c0ed02e126463288636927f04f48878ff48ef32bc450c80ed16b1088610a822100590b6616c87790399247e81d920a8ed311d43b44171a01205c246dc6311b1d22c62ee84570bb10b066ce8748857f0b0415f8f3490c33ee412782d10c710c4e901831290b716cc80f885690b303740b0484989ca162428e483d8a563f8c7bc8636868b1a343438b92820f187c1a240f981f2041c01648398c7a2b7240ec19d1a11155e0ce8556902f1a44793481388e2338a408c38111b5203e03789be901315b48d047f986ba339a3fbc03100c513a60b384e88a23017428843af82ee0eba3f9c06b10911e2631887888f8f0e0c96e433f860a0cfa3e0c49f20891ede3458f1e8f3313d49694797860646623bbcc29187a15fc61a45c39fc6170c24844bd8c6e18ec25e8cbc88331064136423b8aa208ea3b9c04b20551dc60d288b0859b07541e1417f837203440bf82cc8edb19f442d476ba52e3e223b3c5af0a7e13042338dfc8ecb138473745f583021da22a7c65d1e6510ce340867d2402153c67c4233833e0f4402087530e9e41f439986ef100610cc41082330ba6190c2fa4737869612e211cc4df1bba08e21a6c38906991ca631992fe8e4b15a4881471f89c6482c2a080e322dd1c0e7f1848c8de309246ca46eb83ba48d2338d2db0829192e1c382e31d851926311926882e303b40b846478c9a18da310c63b0c6e0b3c32c4611850e0822305c2ef0625180e31892688bff1ad436044b9897248022fcc6df06fa0f122f7cf29065a39e22edc49b20d9167e0cf81c886b713bc23a835b0a1d015e03385dd1a2e011c150805689af1a5480587f91c5d12e636f83c7078a27ac369449782b605840dc855488d7454c215442d8ce21aba213c6e524750d361a691f2884b0d64962442187260e945fb441f8946475a200c195008a064a12ec05304b90ebe06881b102b90eb65ad8b68869318ec24082ae866f00ac14482cf09850cd61ae92a286670a041c082ae865f26ac88143218716498419042dd870a470a16dc2f90692041418f421f8716087c4c8428d80f212dc8f1427789ae3f6213ac5751911095e6459161192d08f635f83c6847706e48ab42398cfa1a0419e41f7883617e20b1c6e324d23c9412c83c4828f03b481d8504813309c431c40978ade3f3a04ac20b02dd01f6140863a80cf11d431d4057811a02f4801402f817a0232009c2231b95003e24e81af1005002e06885ee8013012496140078cb212e431d40038002095c09c829d01760b24174863709060ef2000c777000600040038ead23b1001e000800b000603140038d8100123eac6bf40079c0635b425284a3000d002e00080951c0635b40018ca90186360c03e80091afe32a424e849f1b0a362430482388013380c6b68003093612a42538d8323b2001e6c480131b09001617d87288003380c6b68ca9035601f47b08ca91c0635b40d5807d001e380c6b681ab1952014c00088030e0a00146be8009005e00d46b981fd0006028404e809b1952001c12785e1005a4b0c1ef8d8104aa35fc41e8d868013380c6b681ab1952014c0009062800b32a401b80088003380c6b68001001600146b980090e0a416c42c8e0f1ae900268738ca8800b01c46c082d31c0635b40d580031952082c0048d7123b2015c6ba832d0e06001482d82691afa1c142308e871ca1015e001800f001235c48ec8ca900de35dc00680011f7217846bd825b1b0e19ac22480630e0a1c343d787c10ef60cd416e8d890c960e7448c4009995201b46b780711b0200240008e031ada06ac0038057076e457c85f81650e0a1c2c0ad8d0b0f2e) (ReplayFast.packedGroup 6 0x844c08901015a017c02e835d1b2205bc10582610eea1864055c97b073a184c350898a80a302ac02880f1012e0d741b38261041614ac056805f00ba267c4d188d30eea0e7430c89a713862662055c10300a203c404b805d06ce07d430b826905a614ac43880ab134507d604b83670206014407880ad0a5614c443881f5038a1c020fac9a30d1a02b43568393106624a43d283b905a6105c1964103812e0d9c02883270206014407881f5020214ac34688d3133e0f743568619002626621eec0ad105220cc3bf87a520360ee407181bf133507d604b81f500ba2762081c051020614ac196d0cf1149040e169832e80a3017408182d313b2025c1ae820b00a202b408188e905ae088c448405180a23ac40784051812e0d9c081832d05a6014404b8f7311760984197c38f23810cb6081809706ce0b4c02e8f731176088c1344103812e0d74028809706ce04d409b810313ea266c119c63d1175040e04b80f10206014429881370e02138434c805f1f8620a441387d5201613f41f6823308ca098c1ee851f0a3a0f44010805d065a4a3c68f4233812e1c047e188290efe04dc09a80f10d32017c02e805b0982118c7ff899b03ea09a4749820b1dfe392c474861911c5040e0288097026a04dc4db863d133622a2028c0f1020608cc0288875015702b43468e75038a39aa028c233015a040c0788fbf10661e9429887011e2e3f5c7df88290faa1c048198ff900820fb44188801104e402c270868d015e02ac422832f0a5e118c1ee8fff09ce14741e8805120061682028c05d00a234f479d81f923964c021eec05f00b615cc1ee85ad1b123a42297c8850e02017c02d8465098216bc74986191c962202197c097068607d2119c09706ba0b4c078810300ba18cc134820b1d62235c3d883ed1f81040e04b83671112025c1ae88ef01da040a0f5c6dd223904061ae809681e3025c07885350a5604d448d89050202219448b863d13362252080c0971de20d7446040f1826e025e07880ad046607ac3808097131a1a2c7e188311002040443881c50a5e40a2080c98d1f8620a43bf868b00b60cbc09c80e30202234c0408ec1203624a47188904865f06fc099832f11a6276c9628905072624a2197c98d1f8620cc3d2805d07720b4c9318905245e3ac204bc52b012d08ce078809704660c9e29589a281e302b411980f1064e23bc02e805b0672246c1ce839313f624ec962837f104a038c080813b111226ec19787011d4e3562197c0ab003e0cba078c0f10e0207ae298809681e3016c02e83390b5602b419380f103d6235c72889070ade14bc08092c5072624b2297c0ad00be017402d8fd71cda3c4c7808d0d255239d20f5c0f1015a0c9c0df81c500b6235c43a8101027103c602d8fc309c220a43ea84ff01c649fc2708fc310521f5427f8ff90082038c41888010b560c9c055809d00b615bc2d9852f26021c1c826813903d6059489a80f10192032c6c981791cc50c9e04b8435046602b402d8051064e038c07780e70a621c0409c81bf0c5a15f49318e510d5e39d441488310faa20042d9849d035e0ae42c0852f1ff2018c382870710061eac00683f48b03016c0288853120e1ecc3b68cea8afb016c02e8339015a08cc04b83270a62016c0718701027206fc31689bb0a5e16042be80ef12362174028876d8732418a316c05d00b616c43fe88050efe1e941dc82d3067215bc48d922f1dfd15be7288f548a5f017c02d8ceb0a2e350a193c097046638fc081c30d137614c4040903301e61f7449d87851c62406c48d40978466025c95281030212358474592a501c600846e4896e8207025c95280e304663a2c6c881031c7e3582081c0ad012e08cc74585270e024a94010805f00b6040c6b3896f038a03a473685171e25025e02d805d0672025c6b081bf04663a2c01080ad120200847df8327105236441c987d5124a4b148c1896e812f06fc29783ed04663a2c010856f1202149c7df870112de025c41884ef100244dc4b9456f8a5e0fb402e805b0eda149c04bc0ab013a025a297d263004208cc74589010d1a02ac04e86af1062200429781bf026618b4293870103d625bc89b856f12e613bc8dd462d84663a2c01089010d1a1abc41487d51ac23fe44b7452f84663a2c01089010d1a1abc414877f254a038c80d8d910a5e04246b0452fa54a038c1198e8b004224043468df4864f1a3435788290efe0174176830f064e39d204bc09703d508ce93186310a6a02b40108ffb12020e744c540ad928618cc11980ad013a0174297826d04460ba2297c23300ba09aa119c9610c5a250c297823312c914be297835e8467250c73586a90c5a16ac119835d0c32010c46f895c846725944a787010d161ab4413900b105e201c41487eb0faa250c42680510a5625244b484e11eaa40cc4aa89af0a823fe428f851d033e139c26381670466071a4b4c70112ca253c34586ad10521f544a48ff91ffe0fb444dc4c1200518b6316836712c918b64a1889b12ba18b444d895d1cf233dc4b44e6b8a621c0244dc94f0d12186435688290faa226c7358700913715cc2ba8955237e11d4277863b12923fe41f68d170c7a226c15085dc9cf32584735894f0e021a442bf835f12ca39be15e865d1ffd39ae298894286f31a04701828706f1398602690ea9cbf0a041bb4e598d060dc443e44b986fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20260368daa89e313c44044163869e058a0a2c0cd028926de15d8d788b1b06a42c6435b8ac60d6a1bdc1a3227105661bd81588397068c0e5427d99ea09f2426d01d10991f9e31392e686af0d5c3f3473d8faa23a230ac67d0c29101e7078bf8815f0d743d9873d004e02ba17fc22705fe0d7418f80f70e510bfe17e82ff080e446a16ec225020a0b724d3c57312ed267e17a836c879b0e1c17183cc92b3487c27e42798a7a36720abc15704f2156434089ce84f3055c2ad4153870200a400c884d0e3e09e40a980b691eb23d44ac8d2b1d750c763468af882171a244cf40438216089410b804282170e348a8832302161eca021c38d00861ecc18e49a383ca02da4cfc68b0d1a2e324ccc0ed1e55263652186191489262e0918b750c322dda4c3cc210c32308a4c0c13d06d925ee920924c8fcf089c3f34973a55a351c2208f889293105459e48c181da4822182c133026a0f1a091c8c123fa185c2ec85d71b1e3d4c3518949060a0d44091833c92df028c1744199808e012c0cc496d8c260f7c7be4969960e2d4c1cb8b149183185c2eb84091181259627884f389e6250a4b0c63d1521257631e8ace9183257446086170bae363c201861f0c3218f4560495d8c2e175c460895d18ca18742018c2292bb185c2eb89610c3a257430b85d70806185c2eb83ed0cf630ba4b0c8c10c2e175c1f68ca30cf632024aec403188d230630b85d70d4a092446091750c2525562b586e5200d253e43a85549293250c353885d07c60c0471b49438452086401643bd877a173a49dc1d7027124b65828397162524a60928338924b20ec27e491b87fa175a48bc5751939241e30b92e6920b1a8c2cc86d49203027c89148f989de1a0a477d18f107d23a61f68ff891c70f7c7bc45a78b4e06e42ad48df8d0e15e47ff48d781a20582469d233097e33ca0f4c1e906960b9c1e1489581fa2242333c34b1de5196e333865b1f2d0c4e27080ed062613fa16dc22505b5100644a89c8879b0d841e640178802005a466c4e322fa3fd202dc1e700b523163bb85790b1230aa45dc08b0ae20652328c7a5065d0f3637283cc8c9f193c32880b6884322ec5b288bb08422eaa460c64f24a212d431b48bb99c60e4c6dc8b7a915348f42a248a585be0b9405b489f977e2fd41c98b78865f266c783832e912b3384504435f871e0d7a30ac6810c29214e1b1886c86f30b9c4294017802e0de2448c0171c4d222600b8cbe910b005c6cf4881802e382243ac0171c0512e600b84b88ee7005c3b94871802e35da110c017044103e600b80f8897b005c25e486d802e284a190c01706410a3600b828c90cb005c8394009802e002242ec0171d3d1a9e00b86a680cb005c032427d802e09f20acc01702b1214e00b90f2909b005c8204845802e4bd20c4c01703111cf600b873c904b005c4f54729802e1ca23e3c0170f8d076600b81d88fbf005c96147b3802e49823b6c01723711cde00b8d368e5b005c80a471f802e40ba203c017080d1c6e00b871a8e03005c8f2462d802e45e20e9c01703a5087600b821c816f005c05b402d802e00b22c8c0171f7916060e291368afb44dc3ff868b230115be2ca91be8a5f18f456244e781da03ca20bd15b0ab10f7635183dc881f18f455e43dd802e1cda1afc08b055d0d6620a90110a7d0cb6013914c84d33e947cf853d1dd9098e1c08e5e8467103c922850e83eb4b3c05d82e883870d747f44103897e169a080c0171c061cb401640fb8b2a4712057c0172409027632a86d28103158c91d405f8c9a48e202dc3610785014601b92928087005c08580fa802f005c299835f0ae6010c747808080871e2400b401f87a20fca00bc1c30e02027400b86170206014402d826305c6097c0fa801f10622004057813905ba010c02f8080815f038c00f88290efe01440578109010216447288269020208ca134d085207d08ce47c901b118907d600b81c309f618cc29b41c3802e185c04e81f5003e040c13480e30a62149c6b088290faa01441719033252a26da00fc0510b22007a057c99f0c7a229200bc017013b040c02889f505c608ca02ec22b0bb1005e028801706b201744ee40218dca079c1e34017802e07d4028805d004236442c889010f5a09aa02fc6df0385005e04e805100be1194298852b01020fb42c88e510d5e20a4418877f0faa20041b0805100b6005c0ed81392606038c28288d31fea24a200bc0510dbe010c38081c3002d027602884c1015e027429880810e02010c36f85911ca243247ff40af80a20e2486d84c5020602bc513409d8fbe07d4057809d00b604e470384dc864f15a490d4103820601441b0805d0c6609b2081c05106c23a2c081805d00420994196820b064d0cb6680805082073a2c081805d004209941058109064f23349318eb11201040e08181f586c20142081c5371d16014402e8103004225b4436826503ea082c77788cc84d3014402d81e7027107d602886e5070a0f32081c6e5071241e2080c1332605007e72886aa802f016c00f8017253d03c66868d490b5a351a056c5790e3d02ae2b09196812f0e0c78e4051812e0d4404b802100a202ac1b38986815704040288d910042260448080ad00be017407880ab0c323c2c3ba40f1812e008402889010202364417680f113021a3430b826304c240e4943832f0c7a227a078c051012e) (ReplayFast.packedGroup 6 0x142080ccb3020133c605a8df0996b03b4696485980ea2162166c361059920461408811196907ae32681ea99c71a345c44cdb857648c2661d185232932ce03a80790ab131ee1c189b4929f130437547df8fbe253a5d7c33511112e4631e8ac695632aec31e8c2e848309043084a939c8a0dd252cd2991bc504be0f3812e94a319ec5c74a4d8c7a2a9a38fc56b070605445d78e610e3d292e64b841518d527765ec8415179525264a48b2a938f03b49038d310d55235e076917d0a2520b620d8dd28ff32ac459547899d46144a0eac1d503c60d7220bc475255e158c03e8621097e02cc20b476988ea4abc033827f005a21d48bb91bf01ba20b23aec1d70b9d195e8fa911885b30ae41db82d8875b3fe41d6462594022a542898a828bdf11d4957862116b612c62598490871b118429b438b98ca313c20d8c22870b119c31f863686ff09fc1a4435da3fa096a1a3c5b90f3d0cd604f9016864312cc25886d6863708ec69d42f988de02da16dc041132903de07b81050059096e32a8653016d094e36f8656848b0db461a917e844f070c52584e51499087e3128c7a83f711d42b185590d9a4aba0e1c4e309c22962084c10917221a545d241098d2e1a6464140fb88ea0a7a002cda50f120012021c76d1fbd001e0418492800b070c00287f9000a0d740214005800a03ec0038347043e084c0fd40fb800a0914003403b87d2124a002c35d0642001416d835d04b6158c40980fb04a6042435182f905ba089c69a803b0bb9096e00286a304a603dc08482f9044e27d42ee4253800a091617c8a508487314462c87b518c1001600282dd048618f46ff4243953a2aa41c98ab4847f10342ee422598a2319c20d8c2484270904122838484130c6c01641e18c7618dc32a91de82bf1b2431b40af851202c405a86551bf61b62026c15f03721b52002c00519e20e2c54983fd081a02ba002cda5044e00141a381e11fd247f4549804d01ee0e3412081fb82560ce201dc04d0d064a641c6824104ca082427c8225039e030c3b44005844e47f454985d907fa10343d9803b06fe3fa4002825b0c2200b406883748077089c19a803a834f00d4129403b82162a4c20691fd07fa1ecc52880f7071a07b407180af06ba089c0b785d90c2e376491083ed000e1aa41868537026604ac2b788d713ea08fc31c86371f7211ec240803b0bde277201dc1a7138e090c0fd806b0076084c3ae875b0e0e439c08d8d4683f736f46c981fb196d090e121803b04261d6c38390e71a99090e6f28cc31bbe10fc121423f8d7e1af432a86cf047e173a4eec6ab10521f544ee85050c7a2e124fad0bd1a390c6e43a831a871b0cdc0164217897e188207dc6a305f224142ca80fb241a157c20b88810c6a085c9704043871a15c46d48042862f1a843268637062e32cc976456f8b2a27d42b74aeb8c7a2baa55bc63d156d0c7e31f92ae862f18e4670860e85fb030c112400786ba001a127c0b5049d0a0e2dc823f8b9206f43b6405d9ea609ba003c2dd00ba001a112d2cf05d1001e1138a93044a0e2c1bf800705fa0c7a003cda5044a0e2c1bf82dd000e18dc31d8b5b226233841324007844a0c5c6d28ce307160dfc35f86bd05ba11ec237847519b6001c31c82030506099468f871b0b8a47742e740078c6a001c11f820899c7089c112838b1a560c7c1bf82fd85fa338a695c1090f1214da121c0350485338e2ec862719b721841c292cf04c92f5e6868d2b1e212ebe0a8856509ea11e42ad4043866e010a5adc0a1014619621d6cbd7075a0e945ad8bae981f313c4edc63d15910fae4ed8c6a844b070c112431b88f20faa112c32104490b26607929b072e0e745ac426f84de0b2413542258636089467143238c7630cc31b431b8646041418d86810cfe336c71b4d598abe3b4269ec56923a934de262876a9a5710ec789496f816a25ba425c0290ac211e44254d1f8162027c1744ce399b618dc31d82cf19c526464c88ce2870b0a2461542dda3fa0e1416e80af044e420219bc3371a0311cc31d4cf78a7a358a67ac08309b933ce25784dc99c7477c31d4c9f993e348266dc07908e602ba65fcfe323c218da2f4ccbf0bd217ac7c74cbf9e82179c7a54c9f9e8210fc7a24c7b9fc631062fe863698670b3c1444c2b800e18e2304c60923c1302e7b68f6b087634ca300d1e107d511ae300846a8487018c1218212918b1aa429b4777918a1ddc6198c4092e700cc018800084eb25cc13a476b8ed6302c95e8d4684eb352c7ca843f1f19095e13a82569843038c811425798f6327c2c4825684eb458413a825698174a0421b8d4096eb106c6b940fb8d4603ea5afd09916b92a4e11385dc86430e2c1908cf1045649c418d810515250ece09e83b295f305bc2048cdb045a2242558d20b16790c861159081045633c46df832094a30d748da41c3844e070a319c63d1509054e5258a51083628f2053c4e51e350176113835d0c66054c137805d014d101e8ff840695270ff43d94a439286372a509cab10c7a302a4fdc21b0bb927d633e879e93d7341c3ef921693bb2a5c9058a9a93b718f456a492d925a2d224ecc63d15310b26164824e939f2a8c31e8bca93872b644ddc63d190121265af863d15250bfe31e8a0482a718cc17f40238046054a284c69110910d5e1c2835687c70f8c28448138ac6204a482c6dd1209)) (q (ReplayFast.packedGroup 6 0xd346228005163e147c5de82ef1c42147c5de834d000a151c5f98b1f074229146228af1052605bc6118e3f0d62038c328883285272b0c1a68c45000a2c7c28f8bbd0a8e2fcc6e58c430d121ab441488330f1e1e940b78293231a04ec1df81bf052f0a5c1dc43bf869a001458f8c450a3e2ef417786892072038c3628b77074229142b88193031e1af40418537077e311c4c28d3085270a4c56146c58a3e2ef42a3839317e5147e1df8c47074229141a68c45130a0e0c36287250a3e2ddc2ee810302de0fb461c909b1845147e1c1851f13691b161d08a4507060efc6238d9b074229141a68005163e3114105877516ee025c61c83831e3204ec61f911f1199151e1df8c470742429c52243bf877e2fcc16e8b1f069a311485188290efe151c1059099177a0e845228571084e30fc414877f21322ef41d08a45069a31140818c391ce63ab22a3c3bf17e60b7458f83a1148a0e241a68c45214620a43c786c30ae2151c5de8e6501c6076c0c9813b074a46345bb82710dd209241708c2a8a8f0d3462283bf17e6428c41487d5074229140b785dd18460fb4282841501c630e40ed927c877f0d3462290a3104e3f1441487eb077d147e11f828721021f1a1dfc3a1148a0e5c5de839d16ee0c041df813b012e30e41a68c45119a13947c3863f0d8a18dc2338546874325c41a68c451b4226143f3439f92ca1a0a1a6c36713c21a7c466839f17e60b74371834d0a5a2c7c5228b6f184603b40798bbc873f27842998c3f24de311c466857f0d221a7c1b3898312fe0e5c1cf83a1177a0c0419e81130a5a308c270851f213e1f8c3ff85af0c8a43524f0d26f188e2ddc4f083a5177927865bb8005163e0bb44f086e3119a46f4105923b249215b45228313184528fe34e862a93c349bc623839d17e525c60028b1e919b233458c4811a4b62042466c971185e23345f5863d1cee2aea4b8c971183a333c5584971947e30bc4668beb0c7a2aec32582e30446099c7788c30919b30bc4f08c2d172630c430c86890d5a18f455d88330f4a20a43bf89711b32088c1f6816f1d6e022460e8c29176e233497e80e319992e4e617863d1725334e36d8ddc999b0cbc51f4b9391b62aea58cc0051631278661780130c7a2aea420cd5b1c2d1a3e0648cd28c17016403884a120fd02be0578a088b47367c23a92911cd515962b184170bdd123e177813d091e32d42338b9306d903e610d856d1bca03e457c41578706159423a89e102ae168c6d544d38c7633c48ef448f81da04f43058df722fd011e20185dd1c96188431d86370146134c6c8848f008e333220ec4e10d1e15fc40b88ef213e20fc42088430faa1f8c40090330a3a16c40208821083a38aa487cfe3121e48842464ebb87020a046df884c9d731b947e64eb79b320ff40098067255e11d473c841704f63a4c90b4ead9052209c3f58fc51ae517f62fe91e099eb33d402b4ea789324382751c7a70b49004639787af0a2e129c0088cb89d430cb47f24e9f99f63b9421f8ee09d2f014c02c8d428da327cc8f086d09b67343432b8db29d2712cc32c45df8812177a748cf41094e3d1a1acc5690eda02142e78fdf1fb215cc23383ed06b13a362bc90212415153e2a78f709d17158c74d4e89a32a407c9054e8788362c82741c87512293a0610a91bf1b7e21d273ccdbf0ed139d625b85ce9cdb1b846ee4e6b8bba11d40f04e63951e18f45a84e199722311a448c0471e591f9e3f383fb881215b40b790270452164444883fb01f123e619b802d128608fa124c6a50c4e09244b685d68ac315fc2b048e587da23ba425d2210bad15862d788e51c310cfe34f86231c3617641248613067e0f7c4a1423389de158447c884b04661cda730c3fd081a1cda72fcc6701da29d2728cad301da2832718c64d25d912c6051846f096218da713c33f0059058e180837d02c5085618182149c1f028c23784d509213826239929096df0c045b792ee81ff0e240ed80fe91df23bc40b4cf59a2e364c67a90029c0f011c017481f89c21a5440f4e039fc6170c249423d8d7608f26b8c3012321085610a8d709bff46fc95780670df224040dc88889bf746fc23a821691a7234c4828df586f2016a51cc4752006345c191801b005d090618082408b8b0ba42e28a38868f1a8c1a34dc189b602141728dc0927721d48df48a58eda02dc45280851b811806092893a87f70fec26184730c0137962b68d0107f611cc6efc2a1092526fe03b89be88170e0c2058dc91af10fde23983f71bf936966d2828503b311bc0ec4da5870615c46d24dc987f611cc6fe4db984fe0d7a6d5cfdf0c6e18ec0418888842f085c31b4da988e600b2081cd9f0706040a6cfc5710706367c3604da581fe03d41484d9f82a207ea6cec565029e04026c9c46f1b2218da07ac14d01ea064a6c8c46f096637f2683c46108c6341a148c4c30c720a1c01640ff81fe0a4217cc6390c6e0a1417c41038ae211d495789e102ae040a00bc1510aca005c8d74d799af21f1a6c4cd1d00b50cce105808987020a041998089109b34044264d79850e21326bbceff150535ce4d983852451359e23a807c9ac72f142898a2a9ac30c1c3084d3b8dba34c6482825b249d34b631e8a889a5726ac21747b78c821eda68ec2e705c247f405b4cb38dba4bda425c4ef1095216617d8858877b1b941de405180a6) (ReplayFast.packedGroup 6 0x30664f80bd817a36f469080c1223107660b281691d8a03442e340c183b23d2c0608f010186068411284590bfa09b2119c71319a908967a0870b0eaa348402980c11e0202f46de80c31e6e08942508e911e8616e411d8ec5076e44ea112c70500d63ad210bc011025639fa0f7c6351e85076669080bd1b7a00c40f78225244e018c1128f41095207647a380c31e6e0aec6908053017a36f403580c11e021c1410b8803033a3b12112c1d91e8e030c79b82bb1a42014c05e8dbd0062030478084591fc63d0c25287611d8a085c88c41d981863cdc15d8d21017a36f4018806b0182076478042178e0a030c79b8d2100a602f46de806b01823c0475a809f0142026c2528f430aa21db419a41ef83de3d0425480c31e6e0aec69080bd1b7a00c403590bb0182068478041ef81863cdc15d8d21017a36f4018806b01823c0465d8f4703b312ac0d190ba838711d495782170c42156425985f50d8106c60d885d8820f188c08341b188ea134a0cbc19704e239f20cdc15104c505c634f928482a73b4402b8067050e103408041479236250c2ec413580ae019c13f8915081a21d2083c69f1c36392c2068e610d0622040fe87988003088c2ec82230bba06c40ec8d29044606c44df8eb705ca001414d8631044617740d881d9070e08cc0b8813702be04d41568013068648841c089bf07da05bc30b81071a720004358827b105222943ea8599075a0b22083c2e5044617740098343036207649108005053618c41c3823302e204dc0af81351b8216ac1c086bf07da05bc30b828b0b9e130423d82df0336188431b863f02a604ec02682b10d0a041c04c8277028e3094112844a828f051c7d9889e828f2f540a38b34820f1ac4414882f0e8e1f5437e810709fa3fe420a867903862664597410783de1144083838b0895041e32b866d020e0b640b941ef96da2ed41c98be882a70ab47dc828b0002042c35888290faa07bc11384fd14a6041e51e8153020d07be6638d3f11ea25cc0f782110eb61c1c85f40018516026413b8cc711fa195c112800101da3a1c59a42df855a26fc16f42e58026088c0d882ad05363ee413242df84f602da158c7bb0f7a1f5441786b118ea13f46018b8707262f3214dc171044606c415682330bba004c1a19221137e0a2c6e083510b56099474b82b10a2204cc14d819b1b6611ec31a82df00d6195c6a68d330f82351a16fc2d91b990ac61a882650c02144214dcd3b0c4105c611185dd02de05c2119c2230bba06c40ec86bf04660a0623790fb0c6d08ce11185dd036234a40ec42219b6a2d420ecc6c109160ac20e8c35d0cb106c611185dd036205bc318863b05363f341c641b185ca088c2ee82df02de18c4009807908fe11ec360829b185618e412d81b10d9e1d741c641b190e232cc1c641718c620e320afc38f02be22ec4cd80d102e1057e099815e82e305c46df91fd044236e4016417187fa38220afc23302e20e3c2b8808b032e06c48fe82331b7e1b0492d8e7711b61b9c3b481d1239a037c34186c902be48b40ec4233a3fa15c41c786c10116366c2db8f77245609ec0e94171811615c40158029003a246c1fe89eb206e341c37d40f9a5fa1df4807878d22fe30d48c640998682026475d8be081330a0460c809907262e9204cc0f902e2026411941718696329407c924f0dba1af435d86a30db20d046c389ef1b7e18dc261846f255e1cdc01686831fba3f2207cc34b194a1a8c1a089ef0ca603e4119838f02e218d413f8dbf0ae21c9490b929107fa100c730802d1c523f243414233800a2d3453a8233231a04f46488341069632941b489ef102639e2119c005169a1e443c08ff52132025472f40f984e20dac07c8171a4a60d0207cc28118320d2c65286a3000a2d341b489ef14ea03e464d81c502e2319c1df823319210efe0028b4d050230640e2903d01c60d044f783bd8ada2be207cca75069632941a08005169a27bc1de879f1922320c2b984e5127e397c07c816e877b0d2c652828118320e4c6b78ba486970a041cb8c1885030d2c5f0834113de36fc8c882811a021cb21a5c3bd14ea0d041c3834b000a1b7c5a6901922563244633813d091e32d48c6820b04e20d242ee434b869632921dec34b214e32921a5c125074a2e921a0caeb19410b9e8fe864e85c30b447dc8c2a84b315fc32d854e84a315fc1a08816840b08141b941e98cc21332097d05d0746474a092d06b0c06008412491fd07f614da010c6e5069607a467f802103ce04bc35f82e123fa234c128812506f2096431b88651ce9096603284bf0b9d094607f8d950de2084a07fc37d0696008412882e706fa0c046c583dd0cce48fc142828702c603fc3e386371d26102c1fb853684a30d2c12883cb05ce0df41808d8b07ba199c91f828514da18dc7498b5b0921094677d83bd1c8a365412c82510bb10ef61be83011b160f7433385648673394454742e7877a0efc23b83bf05ce0d2c1808d8b06723bea23bc2590bb10efe77d834b247e0a141df42e78dd23bec0a483011b1648fc31a82e705f10ef691f82871df60ef40a686a708ee097c2eb44778dd20ef677d834b247e0a141de83bf8786078c2378884877b0d2c1808d8b1df6094419cc3391252391423b8378821b04342c843a18dca0c842cb83bc85270a4c1a68005163e185c62281230bb2082c7588b768527))) (q (q (ReplayFast.packedGroup 6 0x3d041e98fe31e85026e27d80090a1a348479f809b017633cc91340bb813600dc03187070f56007c1f98f41079e445a04dc037086a11640318f410e0e1eac00f4045825a39fa007c49f093a3d2c4128f46801301146de8d2101763cdc0048f47001e3c040d180bd1e8a16b406080b91e6a026c14582d88173014c0d1849d219635d204dc0451b7a348402980bb1e6e00247a3800f1e02068c05e8f450b5a1274062867f0d02028472c8ec500da0edc42a404580123d1c0078f01017a3d142d6829a801f00247a380c50146027c050862d017e36f479b800f1c46011439f809b05160a3c1a08f351d8a06a4103828902d6032c883409b808a1c5404f80a1014618b46de880d1a41011604f80a1014618b46de835d1a41003e00780091e8e0ebc76281a9013e0284051862d1b7a01ac6908031017e3cdc05e8f4500123d1c24e80c10572178a007c539001e056c76280451b7a05a40b58f011c4602fc04d804b04c9026e0628539001e056c76280451b7a05ac71180d300120cc4156404580120314340853902b60cc42ae8ec5001e059404d80b91e02059c71180d3008a37bc23c87b282b7003c0b280bd1e8a00247a3849d018a027c06e815b06e206bc79a815d1b7a02ec05c8d211e6e3c0440785ad076e1d540e6415d818a003c0b280dd013e056c1b88f3500de0afc0048f47035e348405e8f4500123d1c24e80c10062178a007c0c1001e36f40ae8f011a42069c0968e7f03d222340e58ec483d30b9439f41cb817e3cdc69080c10682208a0d3c009035e3d1a0aec0091e8e068c05e8f450b5a05740e4400f817a3d140048f47093a030405d80b91a423cdc78080530b5a0f0c1db82b903961d3c0f7800f0a62256a0aec2df0ea5002606082011e0206840048f3f1a42476c01b87070e2605749638df31b7a02ec1db8f3682bb002479f80c1040234848ed870b0eaa3c040d081a71b7a02ec79b815d066a16ac118415d834e36f41008f0102ba3b140b38e23008a031406980091e7e07a406080bd1a42476c38287a7052a3d1404d85390b4a3d0c1f287b3107a37ba0aec0091e7e030405e8d2123b61c143d38295018a3d1404f80dd02ba342c1b541a780123cfc06080bd040234848ed87050f4e0a5478080c51e8a027c0b481a71d8a3d0c06e815d056314e42d2429582ca002479f80bd1e8a348489a80831b7900260048d20834f05b40d342778aae3b12004c2011e020a5473f819f00a6031405e8f4519763d0424d827701763cdc15d87091aea3cd410382b100e201b47a18ec501ba0022158c2011e0232ec7a0827701763cdc05e8f450936014c75a870505610a5602982011e02031406080bd1e8a027c06c8127060604ac71180331976018c7a08705093609dc05d80091e6e3d0c0388eb484030a5479f809b014602843808f37013e18b46de8d2101821fdc383871300620314050809b23ee331403f828b051e0d0479481651e6a3b14100804f051205ac39683ff05f626ac71142958136028c05087011e6e027c3168dbd1a42031433f8681018202f47a2838d1d8a44d48fb816b052a388c79480d30ee60f3c947438d813e0284051862d1b7a02f47a2809b0e023cdc6908341101a1c443d385bd066a08ec1b5c53906d50d06062867f0d020284145828f06810dae2d28f428683396479a42bb8182430a156c165000a04420ecc4991e85069e0ec8e22818b0aec6de80bd1e8a03147a0849b055a028c050809b1a4209dc78087011e6e0e340d383410baa3cfa1a0c0c107a21fdc018928a834f3cdc79481a72166331213bcdbd1a4200c405e8f45093603041ae87150f8a1f3426585ab066a14e404f8cd500fe344c13b42bb8182348486180b91e0202ec79b87050e1a1dec41b82ad018a02e40f48f3f1e0202ec79b80bd1e8a3d0424d8059018219ac7a4846103df0edc75a83c3128907a605c8f0101763cdc69080bd1e8a3d0424d8059018200dc03187050e1e1c243d387d103d219947a581a11d5e3c140f78f3483d302f47a280b91e0202ec79b849b00b203043cd84d11e8616ac11d8ec500da06742a98d750681031615680a3057603146de80bb04d9031605182ad05763d2465d80c1017a3d140628f371a420dac0f48f4b075a44bc36785be83d3127c0f443ad817a3d1403d82ad018218141d68f430932132c2d5864d12010eb62a68fd9066903161568cbb1e7e02f47a2807b01460aec7a482d30cd63484062838d0b7a3f74214849f1e863d2c3fa854d0c090aee22e846b13e50ab605e8f450146027c0508f47093a0ab42d68f010c5a02fc6908dbd1e6e0aec7a0838d08ba17f421886151fd50e3606080bd1e8a3d243fb866b23a10aee7a3838d1e86027c05080a3017a3d142d68f010c5a36f40358d2100a602fc79b849d01820eb41478f350c6a3d2c15d8665136e346c2c2910b0f9d0eb604f80a1014602f47a285ad1e0218b46de8d21018247da1c6c0bd1e8a16b4780809f0142028c3168dbd1a4212741ec80c108d20b943e2436b8f9a0d7606082e4834f34840d38f28869718d47a542ad855a3d1a1a0cf4b0c6a3cd2172c7090fed0ab605e8f45093a0ab43e682df8e120ac606085e4855b030405e84cb1e890a6e24e80c11a4200c492c427b80a6348213bce2303b23d0a131c7a71e09030606080a304c645d479f4263817a3d14112c4451a41) (ReplayFast.packedGroup 6 0x3f8c9134055803e02e471180551d8a05ac6908f3f008244ca02ac06b003e388c0968e7f0192047c7a381ad00aa06241598fab1e823a446874055825a39fc08f8f47035a007c71180c900aa01ac05c8f3f008200247a280bf093a3d0425a8fe3110a10d4159906101a902fe21b849b1972145c39c87b9224902e600f8e23090236f405f8f4108f600e40b6816b1e023b146908c9f1b0a1c140968e7f0022047c7a3403d89760f9403c801f1c4600247f1913f086a031401e81b9036a1d443a787571d8a3c0438987d102ce02e48938f451e6a18d4265849f1e95031605b85a11c1616a2060c01f1c4606cc0db82771e0100e600f8e230072142c69040bf88aa3f8a05dc01f1c4647e411987308173007c711847d00a333546de403d803e388c0dd81b5037239fc7808ec502ce167a01bd301219a3a9a01ac4bb1fc61fd42a8845d139216a2018c21d0221007e00f8037006201442b48e028063002400f80311a423d6401e8f29006a02e47a285c90b7211f42628f011e8e3d0c15382a30346128c0388f371e6a0ad485d40b9803e15a401b84c10172148c28687028173130400f8569006e02e424685311fc502e601e8031006e115405f80c10bb100f600f8009006215a47ac8d2121060a8415480bb222a3cdc79a84c51e8e172c7a2849d1e0200f405c8f3f089217547a44037803e16ac7a080371e8a327c24d80bd899602943e640bb8b6a16ec88a40379e8200dc0628f3e806f007c2dc8f471a423d0421d803700c6085c38240518a62007a01ec01f0b564c0486690e08063007c2d58165006236f40c2817b1e023b140ce803d1e7e01447a281c901371d4c38493011a4101460188dbd0316014201ec0311b7a062c00f84c51a4200c46de81851e0205ec762819d003e16ac0b281c90ea61c2401e90c280ff12040ec84ca807b00c46de81851e0205ec762819d003e16ac0b28f4503921d542248f490baa02f2018c01f0ad6059403d803d1e7e348401880bb086a170c64f403180623b140be8051898a007a018c0511e023484018801f02ca16ac890881c80a300f479f8165003e05dc7628051025239fa028c5c91a42014c0358f4500a23d2404d807f093612647a08f4308ae3f8a04dcd21006244b203fc1a50e5e1cec097880280a300c42249132807b007c0958e7f007a05942d58d21226a3d142e48f012242167a00fc051086a026c0668f3f01ee007c0b2847d1b7a00f48998d20803f03dc04d847d1a42014404d84631b7a007c0688ec500a210d43fb87070e26033479f803d00fe05a4069401f803e09ac002876281ef3d0c04d805108b23d0425080cd1e7e348401b83d3086a024c06ac0631a41033604d845f00a102ee018913281373d140288435026604ac7808d211cfe026c7a0845508ba3cfc7a493010e0a1c343d3877b01aa3d1c0668ec501763cdc335883681ab4c0438787d10b5a127487040cd897608ec0dc8f430562168205dd3010e0e1eac382872f23fa00dc7a0819f00a601b4066877120ba1a6405d837b1006127c24c8f4b1e86348c1f2832901aa1bb40f6802d0096141c79440d587aa0f5c86840bba6021c14397905d006e00241cc82bf10f205940b48dbd053a3d6204dc0510806026a052d0cb1a41026e0958e7f02663c047a28d210bb6145c7a3849b0822014479f8465006e4c041e891690c2e1c1438387090e5e026c762817f0476123204dc5db0a2a146c0cf805300da033482e86ed05ee174c08d917280a3034c06a812b1cfe05144668d2101363cfc028869b0db618ac94786d107a23d02028c09b1e7e01441e880ba80a305740828d2101363cfc01b80630e0e1eac38287a702b6038c1f984e109fe1f4c80580511e823f8c7a180a51d8a216407b8777094636ea07bcf411e8e3acc4f98ced0d0a18147f5860e814b1e9c397905d083e1a6475940519a42026c79f803700c61c143d3815d028a00447a38daf0a72158c68980a51e8608ec2388ec501ee01b406681ed00a105760ad8d2101363cfc01b801f1356057488b8f41244e0f44946415d9a42026c79f80371e8a089498087050e0e1eac1318f431fc63d041e883f482b734840a2809b1e7e05940ad8f4502ba44d46de415d844a05940c5817b031a3b14036819d052634840298037260237cc382870b076a1d540e484c710060acc16a8f37225217fc135415b80120574762815b034e1c143d385cd09ba11f47a384af1e8620d47a041a781363cfc690803701aa018a0adc09b1e7e348401b816502b5057604d8f3f1a4200dc0b2817b02b736f403f87150e1203543fb4145803e14da06ac09b1e7e0024112922719e63d1204dc09b090a121c004828109b9026e00f81331e0204ac73f8d2101363d047a28c9f0bb6145c7a38f411e8a126c29b834d01aa175479491590e0a1c1c3d387131aa63d0c240823b1b7a206476240d59e923fec33586611e6e3d2c16584bf12fa1a7448540d382663c02062cd21090e36f423d8f4309420f6404991188137007c04d80bf24424a6434e85368183035406983df1fd610ba05fc0051bd5026e00f816501363b1465d812b02663d1c6908e7f1e02051405e85d5244214dc34e896c817b1c2c85f8f288137007c03a80d107be026c2b8817b148633a204dc0051bc5007e295809b1e8a143479f822509f6348401b93010e0e1eac00f83f30177)) (q (ReplayFast.packedGroup 6 0xdb2019c39718c61a8c00e8acd132e18ec233815f1a0239e46df8a4f18a61cdc09e868309be1512012c12517fa008c5e3802518c6001459386a30c6e119c31c8271003a2b344cb815f255e130c6df8a4f18a61cdc09e8683231a137c6b5402580460e5c5e34023803a35c4566401f827a314a00ec63d18bd00460028b26801f1b7c369400980123484011800f1e86116422a8f45003a3cfa004c01f1e8a00940088f010012434a00fc00f1e86007c79f83d31a4211149474025803e3cfc6908023001e3d0c25784bb1e8a3d1c2229301006e233438285751d45007e01183df08563de40088f01025a008c2298f45004612ec7a38e7f035a34847a58053001e3d0c038801f0e12046a00fcd21003e4724711402380223c040968f41001e3d0c00f8e231a4200cc011802522ca13b2012c01f1c4639fc064800f1e863d041ec84a1086a327c0288f471972332c39840239a4239fc7a080111e02145c7a38023086a170464f4023803e388c019800f1e863d041ec84a10495007698082630e09004613d802300223d142d6800f1e86128c0d18071003e388c00e8d8120fe444437b873302ca059c7628c9f0022009479f8f4507be00d473f80450cba3d2a01ac009006a36f40128f3f00920234722827d22c500760128f3f003a00f473f805500c6238c04940638022327c0524055802200d46de80251e7e012403980231e8a16b40d18573001e3d0c00f8e2300121d4c3e681c9039a3f6c0b2816705aa02342458ec51e6e0a7415280d71c8a1f7c92e8554807b004401a8dbd004a3cfc02480231e8a16b40d1801f1c46002401e8f37058a3d2c02287310e661d6c3a981c902ca02340e7908305163cd479481f121b1011600f8e230192009479f801d008a008a01ec01f1c4603240128f3f003a008c0088f450b5a003c7a184a3034601c466d8f4b007a133c3e68733008b32e44718f40807b007c71180c9004a3cfc01180111e8a16b40d1866b05aa3d240e683b10ea63d043998cb8803b009400e8f3e804b003c7a1802300223d142d680371a41007621a8011006a36f40118f450b5a02943e6807e8023008c0d1800f1e86007c711803d1e7e0104008801d086a11646908f4100c61c24305401d8022008c0078f43003e388c00e8dbd19aa1c4413d80e0803b00f400e8f41244e009200ec045001e002400e40258022007c711803d1e7e010401181a3001e3d0c305870901a9007688b83e7003a00a425784890b1e1af40c08024808b003c7a1803d1e7e0f4c011801f1c463b1429e84e90e861f2420f4025892e469c04640119a42007c711803d1e7e01040078f430046128c012843500c61c1422c8f4122d2004473f8463057201147a48f3723fa01942f44025807a3cfc0078025088e489c7a484af188210c2012c03d0566007c79f8023037e002402a8f41095e445c01280b7008a04e202ac01f1c46010403187050566003c7a184a3001245a400885e11cfe011402a84b303a101567a58643052501160078f43036e19d4060403d80aa39fc0118045017600f2022c517008901560078f430046128c0d18071003e388c690803300aa3b140db90bb00ea002415980b70966024e1628f4a80ab348400f8e23001e3d0c13c8022808b114c7a0403d890e36f2011cf470046011464f8f47007a01460048cee808b3d1c00f8e23008a348401980630e0e1c4c02a848700a1015600f8e231e8e348401980630e1e1f44382873b0e5e003c7a180231e82128402c80711e8a00d46de80931cfe03240cf8119100601540dc8ec507460642049cf47006a36f47a280231e82007c7118d210066018c382870f0fa206ec0d0805580e6003c7a184a107b21ebc211805900e2002440182b3016e12fc7a58643099900d600f80351c4501160078f4300463d042508f3f003e388c020800f132a3d0a01ec03d086a003c7a180231e820f642508059003e388c00484611a423d240198063014a1c1439f87af0e5e108c2f481a11d5e3cd444481b903763b1473f80cb02ce064443c8393023100f60118f3f086a3d040078f43003e388c02084a11329008e0078f43001232ec79f83d300463d1424c8d2101264c0201cc5a7045d008e25d85b9218d003e00f8e23001e3c040118dbd006b05b401c402388fa3d140078f0100463d1c2d6849d008a02f2011c0231e82003c780801f1c463f8c01a843508ba1fd47628d210aae14e401e85ab139208ba01ac1b90069008e00f8e23001e3c040118ec5033a01b423e8f4501723cfc058843709360f4402c804110061ea2011c09b0906008c0c086c10b7608ea011c0550012026c2a88d0b1a720064011808c813711f47a280b91e7e10dc24d800f1e023d1c2d680bc80ab11f47a280b91e7e10dc24d800f1e02007c71184b708da3d1c02a81a30b5a0724265816502ce1f2c76280111c8a39fa02ac0b901363cfa022c0b91e7e10d421b8fe31e81003e02a8dbd08fa02e479f80091e8a348402993010e0a01147a084b5001e0a344428f471d8a12746c180b1858a0d2c15f400f80f23d140228f41096a3f8c22e812d1cfe02e479f8d2126021c240588f451a42014c00481ab04da003c38d8eaf1e690116022849b017e02e479f8d2126021c14397870900a6002465c8f470b7a08ec1468ec5056601b40d2907e817f007c71180c90089015605c8055086a) (q (ReplayFast.packedGroup 6 0x2f7430f8005160a271c516863d02be2a9a058cbdd0c7a236c55340a59dd205ba04dcbdd02de088c5264093994e0e5c60d407f8abe4752031c6190c3a0a4a02fc405236d014e0e1856480a31de418a4049800a2c82023d2c90bb101165568ac70d6e3e1c1cb8573157a2a846ac8208807b04f407c403395522bbc1cb8ab4804b239c47580331656011c59e84e3006e2c1c0128b15007a2d140288829106220cc3a387d50fd620043d289490ff20124022805300be15dc29f84990b5d017e0a0813f00821cac83f4053804a00dc58a8395160d0116023803d168a011459e4049827a40a40e291870aee15ec1dc8395053245aa01ec03d24821b7401b8025162a2c1c0198b2b008e2cf427188ed0d5e20a43ea87eb12920fb42ee8049142a04f41c9917f15f6119c698890503c202840f283588093011c019803d24821abc41487d512920fb42ee87f901c61fac59e803716561b746cd81dd053e2ccc2338fb522fe15cc09d86eb08fa063a012c0530fae20ac01b803d009200945a580470066252403f923680a700dc583812515f60bd401e8047167a00cc5958053027a429c50a40538fda1e4412240258dbe1934129805f0d420092024c03d0dbe0e1c3608569007a00dc5838047167a2d148538a15027a011688f8b32807b00dc0228b53160e00cc0238049074a0e5c57d8b1512aa00f423385691c1e0c8c310832d0f2d011602380331b32088c00983ed0de62d2c91b86ff129100f65a98687006e2c1c0238b3d00662cac50a813d22fe1fb441586ad074a011201bc03d0706014c01b8fd080a700f41c18b53009215ac36080331656011c59e88ed205a20a43ea87eb12921fe41f680e30bba01ec2e583830332064c09d814d029245fc14882e708ce36443104049808e2cf40198b2b168a01cc816403d8092011c019803d024646dc4bd83ed1076252201ec0490066011c3588829104e1f544a483ed01262c5401e8b5300c62cca01ec3ed0bba175c80580331656011c59e84e3248200f4599853100a62c7c0f5826104aa2d2c004841b03f2349c3ac409380920236372837d1f99012650a80331656011c59e84e3168a0144414883100e61f543f5880116a6252401b83ed0bae17740248b1506fa1fec233863703aa097c1e44049808e2cf4024902881171b7c000407f87da46da023c0331656158c23a808d008e00dc7f9809324762ccc0f0807e808f00cc0458b4508ea4abc31f8b2b16a6011c67a83ed11de2cca046c08b255e18fc2b1809b16a625a415e81030119026e0198b2b16663f0c41487d51ff20fb4049c5a300ad022e2b78b3301163f0c4138fc5255e18fc2b18b5312d24ac40ab808d8ae6054a045cb33255e019c167856300662cac21389551fe228e48ef807f87da1bcc95d407389c63ab2019c0330a4e2d1420491b711da1ac44138fc500e62d4c03f8b3d09de245203fc409236e1ac44138fc510521fac0b7815f1ae6237c4d984df098218fc226863901fa102c0ff88f880e710242938b450b462cf40398b3280f7136c79840738d1610248db89af1d4a13042339004806710248db8a1500ae2cf42938b450d6220c44008b33226e00cc0e28b1480671024031803316a5018e4138fc510521fac02b8b3d00ab16242728f87070a14fa029ca1516561f547fc83ed0ad21fac3a3817300f6124c233917f0ade2cf201ec03d1656285401b81bf038a07045a28569248214c45998b1f09c21ec435783ed10521f543f58fcd206609cc0b380530b9e136c26a834715f60e4c02f85d70bba2c1c5a5843104c208a41c0924b1059014e2b985950a822cf201ec03d0a4e2d1201eca15038a2ccc2be80e9167a15cc27791be806f00dc01e882900a31ac47df804582462bea01ecb2b008a2cf4271803d0dba2d143ea87eb12920fb42eb86170d6220c44008767009315d45994045807a1b7c58a804515f6367c1c98b06808b00f436e8b2b168a1af447681230d6211d40fd8b3302961d94041825b0c6d00f636e8b2b0dbe2c545a286bb0d86285401e8b331f861ec441883ed1002226c960403d962a28540e288e711d62cf401e832502461ac4414883110661d1c3ea88010f4a2524960902907720fb4260849d0af60ae424a872300f61e741d98172807b2cf458a8a15038a2cac4758afb0d1a3efc1c9909b1eaa20a44188b07035e0e641f685730aee1f544008ebb0bae17743fc92c101d6130485d849504c2224407840378dbe2c5436e8b45081200dc50a8057038a2cf42be8b32806f4b9c30b86dd168a2ccc3588831100220a43f584090b462cf42ba84e50ecd00d63588cd7106100ce2968b5116661a2c2b686df214e44ac483816f247628543558b0710521fac3da80fb1679009650492ed13a6338443e91df11621852011c6871cdd007e69d83471e6100762b8838f0116065c1af40118022007446d8acc802331840088b81003a2b340028b27003e318c0118775041602241d28bc6803f31840088b810d1a00745668005164e007c5e3815f149e008c3ba86ad041620a43c7839317fa0e1c7f9856318a604f48c68271055e120c31d4023803a2da4566401f803a2b34111801d01122b32008c01118c2048c0928bfd00462f1c012839718c6193462e86890d5a20cc3d288290fd61e3c3bf801d159a265c177903901c642641058033065e09c475b8a4f003e) (ReplayFast.packedGroup 6 0x3d6c0718437084a23c48d281c70ea641f43998423104217b440541ad80e201b402980ab0006274408a89a522fe1fc43ca81a19982068208bc0530156000c4e885751379045602980ab00062744036807100d6045c4fe8115111606b445481af89ca26f20d6c0ab00a6000c4e88071037e06b47db89bc835b014c0558003022e27f41ab88f10fe21e5466083db1279045e02980ab00060d5c47889d100da01c48d985790fe21fbc3ca8843198224f407f891d0d261b1c31f919d033d000e00280028177466c660400380d201b403583650a5a02ec46e8993000621b44988cc10f261d2c8d290a710f5000e29689930a6a25d44d683650dc601ac03789d5045e15fc70687931086330440b89310c7e0df40b19249078a0f1c182890d10f604b408b80ed000638ca05dc52d0a6a0d94371806d00d602f43f8874d0f2a06b466081af0176263c8d2924910ed02ee03483650dc614d429680bd0fe21e5466081af10da0df43f587fd0176330c4d440bb8aea13941b286e30a6a14b405e87f10f2a33040d7837d0e9a1fb43f1806d00e201ac6fc91a507da386c0879031017621ba0d6c0bd0fda1f8c46c88cf035a23520d7c0bd0fda1f8c495892f124e06b62ba9289147e043a05ec06d00e245fc7db898e8157014c4f189c513621394034806d00e200142a280bf0fe21e54660809b10a6279c0b1891113621a4c036807109ca162468a87ed0fae1f8c29a852d0a3a25e4008841b1ff2043c1f68e1a80a702ac05e80530ac63bf20d5c52d002106a629689a0817b02f444581a782be067a0d2c63d117902f605e81a1800a23c205ec0bd033f22f431e89f6817b067c05e89a4833f01b403591a50e8a1e346608d67127902f66b38409017902ae036806b000a32b4478819f127a33043c9874b0342222c8d28175134a038c20480aa83430e2436f9274833f1b7c002837d086626f40cf888b02a2490c36583770c6a1b4a0cfc8f100da01ac98384d91349067631e88ea80fb3edc233807c80f315c46fe8495010e01e20cbd18910c505ce0b980be80f301e46d44193900e32a4187418f814242e20c6c2711301062e21784310056093a0c4c00516610616599817f8c7a2a1a0bec6a307023c644da8ec703722ebc36941739fea026a0b5c2610bad03c68358397074a09642bf86c30b5603c4264814504a216bc31f87fd0efe1e3c3f587b502e60b740be92af0c7218dc420822f04e22e5c59d918d069e3fd40b58f9308fa375a0bec7eb0efe02641b492af0c6e2cfc5cd8fe325fa3fd435292ed048605de071810482e718fc0b992af182d05ce31f92af1082304a078c397074a09641b4857f0d221b0c0b9883f21da1b1c31f817701e221045f841778c7e0b7495786390c6e09c47f18177027a1ed43f88795231a2c8470b8b1c82ef2dc461d8649186d05ce1cb82590efe1fac3da817325fa426431e820b02de2fa460f8c251d162ae20b9c7eb0f6a09641cb83a506d21b0c0b980f117da251c21081070a5a2fc45f48641083905ce1b482dd16422c6c029c6e30ac63a2c029416d8c7a2ae2029c1b10c46014a0b4d1b109f9059e0af813482bb19cc0adc1230d59052e346878110563bfc53886ac828b13242b041419ada406a06bc6df01ad04a67258248821715a470740f5870603d2084c157020504166d183bc81fb042c08440f7804a2d4206dc0ed09c6432449f40bb86ca02ea022c0e901b603dc07e8293008a025e75d852e808b233407f8ebb02460a4c124804507da1024091868b0d5a20a43ea863d15723bc420a8a01012e2af2022c68b0d5a209c7e28cbf052647f481385dd04522e4431e80450c822b0207ed1fd01b614dc46680fd02461a2c356816f1052082c11482190efe164418a80e3256503f6082829281b703dc1808e6d0c621a7c6ee83530d7a3d4c96c85d90bae3d34023888110ba0f8c06d8777045e037c7208e9d1dce41ec6a440f781ee03e63188f5306a61a7c8fe88db0bb2175c023833f0426134c1f08e2681ef03f4094814101f229245e080f7184e139c46640f782de088c07b813e81f304a407c822302de000437282230bba0fb4466867b176a0e5c5f440f9824a03e20a0c15f12aa03e607c8292827f048c35840f7852620a43bf80f7025f025484c4129977e0464523811f8526046e31e815f158904664c48293020a309431e8ac5007a3adc61d41058c7a333c56240fd85260494373800101f303dc31e8ac7072e2ab207bc63d154103c66248bbf072e2fd2075cc4914923bc461340e9852603a431e8d8f152903a65bd89030c2e18c41498b79214620a4413877f1f8a03ac50d80e9041618f454a8089026a05bc5ab8b71007a2db2075c15f01c103a650d8903062a038c0768b6d077a038631e8a9481930e0469e40bf8192026c06580e115ee02fc00086df074a2d22070c1250195035e1c3881081a70b8c325822304cd032e0658b43002602fa065cb1301962d24069839d15ed03561cb809a81a7032c05f8d711259032e0658b44819b15cc94440cb817e03240658ccf168e02fc0af88e11caa20a43ea8dbf0172395c59c40cb817e1b6c00040c99d7602fe05f8a8a818b0d4c19f40c187da19c2007c64d0d42003a05fc63d168902f627780ab1a2e0d6c0bd86f881771b8c8f940b990261da2058c6bd0d76171204dd06b013600445dd80b117be))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4029807f001601b4038887b10e645fc3f687f10f021e5466088690142219c1998efe81431b6c0be408f80a6023c050853313cd028604780b100fe02840558179002102ae4e2800300a601b4038806b22fe02ac3f8874d234a05d461080be8193232c66089228143002c047887f00a60324050408f8016000c047886b111e0e744338d710141023e001807f00da01c4035808f13aa25ac0e288a909ca2702047c07f000a000c06a91890e8a3aec04740d580fe014c001806d00e201ac465895723661fc43a6811480ff041c03f817100fe014c0058003000a15bc43188cb022e02fa03fc10d00a6000c036806b0306060403f86db01aa248c1c093071296469407682c081ab060c06a8053022e01fa06ac05300fe15bc0c0818300da01ac0c387830e9603520c3c56f0a2606aa03fc1810306041c029800312d6061c03f89e6830f46243a487810a2614b44d44181821a041c0c08d67128101fe086810712820e0403f805283030434029856f0db6060404d89110702061c8d3418180a614b40c1810d00060604491892b231203b43a487d7206624ba0c0c0530db606020c3cf190a923b1a0c1c00b020e223c02986db021a21a40c0c563234d0436005810d000a218c0bc887319821e443eb800b00da01bc6f6878710ed05e62968052821b014c296810d00da01ac0bc80050ade02fc755801082f3041c036806b135205e43c9874b234a05c20bcc107198205c2086c107021a014c8c487450f1a33040bc417b800a23520bcc11702e3001447b4117a3121d344028cbd1d1d0436029800b000601b4035886b000a045c46541078016000c086810710d6258c6b3892301e22542083c3970d86014c00580691ace0e7447d8107082d045e66087930e9604568d2852d12950436029800b000601b4035810d10d6256c370855f234e4bec49188cb19821e4c3a591a50a4a252a086cd6700a60e5c299809a81ab46940d540b18a66014a050c00b000621a41cb886a810f08ac40a405393ee069402980691d6d014e4fb863d117a002c445800312ce2744029918913c6021c29389a4810f01b4038917f0fe21e540d08ebb1279014e03680710e8a403c0d785448017069c001853306ce14b4029800b0d664922005c00b00da01c40438ee300e201ac8378dd502f605e409c408788e6014c1c180d5010e0c1c0348309005a492435a8046810f1a0c1ba83e901be13e2005c10d00a60c0434f800b07d214b406a84f91e99002e038806b022a05c4029808700160a14050815f070601c40c181790d8202c41a98f15076e3dba043c06d00e2045c036806b010e0d546d34087821a014c180869f07d205c41438069010e00b2086c0530706053478c400b80a60354086835300da01c40358ee31baa0524005410d80a605c414383010d3e035403483e91e9a4a6408684f882e331ec02940d58212014e05080d50d3e014c0af807100d601bc0b883531baa3d940bc8ce11e2a0cec1db8207259a3dba0b8c06d00e2045e1aa8ee281ab045c0b880d50372250206ac15f022e035408b839702e3248c0cf896a80a7060402981870302014c1cb81b880a7045c0af80a100a60672050c15f0365014e0c0815f0142338408b80530a0201b41cb893905ae0d540b88edb040e4b32050c11700a61404050896b128206c41c989208143045c029850100da01bc05081ad030f067c49140a1822e014c2808397036206e2029c11702be02840378053030e06dc49181b503730e7447d41b7830e01bc0298397033e06d61a98f66833f0e9447f419d913a22641cb88be830f045c0af80d5030e22cc2bc84751159061e0af819d02be045c06a857f0c7a26e20c0c11702be035645f863d13f1028645f863d01a9014e0c3815f0c6a33840cf8053014206040da810f0fea3d8a0c0d265021e27b47b140a18302060c2ff405382be045c31a819f00a6061c0358de91bc203543328dd1058e347c28c8dff1cf5014e0cf8635030e12b423e806b1bd2045c0af8ce1036e035417e8dd10cc6379c02980a109b9014e03581b508b6014c08741b78c5e35fa0dac69d0c51028605092af1cf5067e0af8117033a06d40cf857f0c7a22aa0cfc63d117d061e0c38635022e057c036806b033e36b477c847d1dea07d476e866501a9067e0af8117033a067c0dac9f90afe26e20cfc63d117e4abc2bc88ac830f01b40378ed70fe6045c0af818708fa3b543f9806d00de07d476686b5126619ac06a41878fe6057c036806f030e3af40ce85ad08fa3b520cec8b30c7a277a08bc19d022e057c36d819f00de01b43f9818703ea3af476683b70367227431e8962836301bc03681ad86a63b3a0cfc63519c9067608b823b1d1d045e0af806d00e201bc67281171da630cc3188e5a822f057c08b86db0302060c36041178d36202474787171c6d04561a98dd481ab258c4fc8397127102ae06a895a81230014465408f811e255c4ea83971261023e3c6900f00da01c403791b30a8a46ac4a040539b8e37a42f88dda801b06744494003800614cc0cf83cd000701b4038806b00a602ac00189d1022a26948bf87f10e9a003400288f1234a429c445400d80a602ac00189fd137a02ac0298003035a24f408b807100da274408a89a522fe1fac3fe87f10e9a1fb43f187d709c60ed40068091011e01ac85086911c6a3fe42a191370a12) (ReplayFast.packedGroup 6 0x760bc8c01003a0c0431e9191155d00760bd8c0518022eb41d38167175a05e409f88271f8a20a43c78c0502f2048c0028b0d2506082c73280e3003a28cc01f82ef0516253409a8bfb0ede26020bdc179180225340028b0d0c7a2abc0af8dbf1ae228cc05c8bad17f605ec601813f104e101c064417b99a605e6600816702e2236c601417196ce05c45ff869720d62fa4600861b129a1ab4414878f02d2001458682ed02f236fc3ba820b02be00046cc8ebb14661af45d680b9069206345fd417982d22d9c60283a51d762eb20bac3831af105c6600801302cd05a660081678c7a2aba0aeca33129a14d45f48bf9099218f45578dbf1d7602e45d68e4917f5056e114823e829704340f940038006097208bc003217504560018912821f000c933401580060052086c0030dd9041e001872081ff000c38e40d780061bd206ac0030ddd033e7708edf087633ea065ce93096611ec6f840c98f1a403c68440bd990e18f456d40bb9182144a03ed26f00d101ae035807c81633ac459e40ab94ca3bc462b40a19de21dd404a8c5681032b2c7788a0680fb41ac149406b80fa020475d806b02be0d0c5dc8a411de2307c08288cd01c6033a048ceff16bd023e36e8000810301a49378c3b068601f203fc403236d01f6835840e80e318f4571406f8c7a2a6a036ca9b140e3844076852b159501ae002906b163501a60358c9900d214d461e4069886a01ac64c806d0c6214cc63b8c97191e13240348c930836175c65f8fa7090e11ec24282810c4101a6009806880db01ac64c861718ee00145a089d7192e186c649852d018a316c5ce85d90bae13841f6820b02d101ae64b806b00d200145a08a691de2333c62d406b8c7a057c57240698c7a2b92029c36f0505003607680f320662d846e187dc801718f407b400380060034414813f001a20a40018fbf00a6002c75d80a080a7246400688291f7e000a005c00b1272000c029800b11f60034414868d0d5a185c4a08619021e004c200400b80160e4c006882900061ac400288c300de01b45388dec80a7014c1cb800a80a706e4005400d800a02040068ebb00d50036006800300a61e3c3bf80690015014e029815a80d70034001807d000a0204038809100d601fa040c00304161bcc00686b080ff1bcc358407d801a1dfc001816f04160014038863d1f7623aa038c00d0efe000c4498eff061e057444b406980d20e4c66080ba80d3231c77f88fa80a71e3c3bf806d00de19cc1b6830f118d0036002805300e20032029c06900e2014c3f5874700160ed4002807f0196065c0cd88d900fa237203fc3810016220c47b839d1ae2230a034c00500fe01c4029878f001601a4036806f118e0e5c1c9836d11ee230c17586a302de337c341821b0b2101fe0388005001901c6029840900a61dfc038820b062a038c27880690ada13cc287407182de014a02bc089041605dc18a40538f1e014c02b80711d7624aa038ccc102f5015e4138fc500a6000c034800502be36fc02b80890102023c05c816711ed015e0af821b045a00140348ebb010202ac409876910ea015c73091991bf5014e03f809100a601ae31e8005043208a4038806d0fd645fc3a3806900d6272c475847510ea46941919243110d0246453863d1341014e029807100da1fac8bf88ad0f1e1d1c0358cc1234a2264084885e80ff1fac3c7874700da01c40358005012218f44d0863d0bba0fb43ea8ff91371002e001807f0d5e000c005868d0d0e1a2408780b1017600144f888f68177001446140b180061a2c34689090162002c0018689021e1a1c07f89f1128102c6036806f1bda082c00186890175028631e889680ff002c03f80b0811f1e3c3a3806d00d6330405040818fd61e3c0368071010202f4660808e817b1fac3c7892b19820202058c005016220a43ea877f0e8e04941be806d00d623ac48c8eff041617740b783ed1d72268420a91a51396040c44340bb9b96043a058c939000a20a43c78cc1004a000a047d17f126102060368071011d01fe414800b00fe0204058800501ae057c055c78f00da01bc05588c3133e231a058c081000a02c446188f7074a3aec46340b18102057c4148ebb01571e3c660877f0e8e01b403588fb10d23bfc8d2820b02de24aa050d1a510d1020603688290fd61e3c3a3807100d618f444b8081000a05bc048c893114e33048d2917f1132217c08488ac810320a43f5877f00da01c41058081115a45fc45380910dbe1b9445f91b3116502462b6854b1dfe224a040c8271f8a000c957856300ce18fc16791df0102042436f8153216222fa047c8d522fe237203fc1250017258c03f808f10521e3c00580051ae20322047c003027e002e0488963001601fe31e889c80170c3447f800302961e4475d80c88007000c005807f0365014e00288928017014c047807f001602c445991890e9a20140e28535116e3a54450408f8c7a001447580b113be002c02991890e921e04047831501da06a2047c00b23121d2c3d181c5052d002e005807f10be18f4443407f80a614b4058800500fe002c001806d00e201ac04788dd1196218c05f817b09c60714454408f815602c4029808f00fe000c06a80a1017a03b475480bb1261035605580b100fe000c06a80bd932600444a580bd0fd2462206ac06d00d646947548749121a1e0428940ab811e)) (q (ReplayFast.packedGroup 6 0x18f454489c7140d029e2b7808f012318f4565403fa0d60014047803f02da138c04891b70c3226344c583ed11ae2c72048c0fd0d5a20a431e877f0c4900fe017808f000a1b747e6839123fa014c30f80fd0d5a20a43ea80910bba08fc1f683fd0e5a1a0c26f84150d5a20a43bf8005011e1aa4319817b001618f480d82ed007e280c56788a31036039404fc5d30ba2365c06b4091800a187c04786a90416002c105861f000a03f435688290faa1dfc047856f00823bfc02d405380a603a4048869b0dba00140008e6281231a1481a87d5000a1a1434d86a101d21b74053805301ee15bc3518091000201063578827201634b4905841500820fb431e8a7d150e2a342eb906b04c2095465f8a8300124a2420d82350b16161c08b8d42812300142ee83ed082a1ec45974053814e03a436e856f0d461a8434286c300a600bc0b3809f249241ac031820b0de617741f686ab105220bc41387d50f7a402c20a806b0122047c6098c0725123ecc2b9894e823f01bc1c9863d154902465ec8b9907263052031c0d1236e018c1f6805725f21dfc3ea8415012103467588d7d1091027e35180e90ade029c02981670d0a016c7588dc50d5e082c07688290bba089c3ea893680b738fc07689ff0c7a2892029d06b01d215a48fe86dd00b61b3c329865500a6065c2e7405380b6195436791fd01d21db40eb80531a0218ec23d85d70bba0984068894280a703a402d865523fa1b7400087250c6a027c2ec891b008e014c0f0409f80b618d435186a11f7203a42b4865523fa136c26086dd00021c9434d8099014e001430b81870bba0fb420683fd00a604841b08391013e2dd408f409f8e4a001404f8390824303a42b7869b0bba016c260863f0d42026405383ed18ea099416984fd0fb21ef437e866d190e3ecc14940538eda0a1c02981210059061e000822903c21754925849280b703a436e856f00b61b5c2cc8caa80b703a436e80010d3602f431b84670c7203a436e80010d361a8404c80a70ade1a8c0c392cf050a016c36b8573031a2e6c60b839317b506368a287ed0fc606320c3c63708de47f40748187032f075c4d141878c6e119c07486dd000215a434d856f0d42026405385cf0ae6061c0c6d28910a1062631e8292830f1f843f59145030701c464a40a78d36029c63481670c7a2b4a053c167005e03a435181710dba029c924810f02632e141c98bca821f05ec31e83931545029e074802f0d361a1435081810d5a20bc3de88290efe209c00281670d4605c42b785ab0016082c6ec85dd07da00540bd863302da257410585dd07da1ab4413900b105e201c3de863d01022b2479c841b07363ecc8188131093a197408781f6802b402c627802518ca2e144ce8ad118ae294c1c58293014e08341078fb30cde03942e8849d099e1f4400a41818c2e436c4c380630c3e3192005c18100162a120c0c77502fb2e140bdc63d152d059e04780e882c315ac7ea41378efe1f5427e8e391dfd04d607691a881d31a6c06dd06b0a6d027e34d815f017900be36f8001005d01366bd91cd1ce100be092809f005e12e409b83da805f027c36f86d3000a429c00780e90de637640b780fd0bba0fb419b842f047e036c1498005004a429c04f8a590dbe04d402686ab10521f544ee836103aa050c62b802f14a5050e4e3841514c9036e00290a7001e03a4379816f01fa17741f681350d5a20a43ea80db0c7a2a1420a8a8881b703a43798005214e003c6ec816f01fa1ab441487d50bba0fb411f809f026a1b7c06d81430c7a281c20a8a0282871ab4414877f0a2618f48538005013e29640078337085e1b7c09a804d15962ae4551836103aa00be09e88c9005e3a7a06dc63d10922a5c4ff80db153503f6346868917060c744e38a2281d3086419b91fd01fa13cc07440fd813e0014341830b25324acc074c1e101d241ac23791fd118a16646fa40e9a402027e07e81e7013e175c2ee826101d1027e07e805b01fa027c36f8fcd23fa15a41d083bb07fa250c68e859901a1027e36f840907da03f47e6837d0ad2429c3428135000a1bcc0b3809f0b3232cc0a186d7098211ec191863f004e0d8416681611bd60b4c35588c9105220bc11387d50dfa19b427e8a5282cf03f436f8167064236220b3c5690dbe173c2cb8d8881fb059c07e90a720d605ec2eb85dd02c609840f08891079611bc716417ba0d61aa41e041678d5241ac1b083c30782058e7d185d681fb47f433f8cf9063603f431b403ba17a00ea09ac13500ee019a09ac13506c2166c2ce83790786078c12d92ae826b1b7c36a867d237d03f6329836101fa288498140fd86c20de42fc40e984be0f0a068c121037a034409c40a581d22bca02bc18900ae30244e1815f14b6029462680ed01fa3bc404c86db0dc2321463c81c51d120e5c6388d6717a503f600089c2814b270c0528785106604d42ef80fd000104d611189c281fb185c35a86b1013102964e1810501c6025418a405781fa296c05280051662015c31892e70bae176462683ed041638ba07ed21d00ad02960028b3100ae0bb41778b8d02c62f4a02bc099026a015c5c680fd0312424c0524057826a026464080570c7a2b6202bc13f10521dfc0028b31020a038c7fa805717a504d60c48099189a26ec56c8ef102be296a00ec13502f20074601817b01f104d66008ebb02cd) (ReplayFast.packedGroup 6 0x305475d806d8c7a2aca01ac03501d62e6201bc005015e00d40368b99192a028401b406d80be00140728b11182e2dac778817900da025a072c0e5073a03ae31e8ebb1535039603580e5172a2e6c0e28a1881cb01ac0728005167e02fc346861f0d5a0714264831881cb01ac03480e51d7601c2072c00b0c3e025a057ca651d7602ba01ac03501ca18f475d80eb15c503f60628ade81d71a7c1808ddd06a61af4549833c81cb017c60a8c8b14ca071401a8c9501ca01a412b8c730d2216c43ff87e31e9a0d4c11c40e98a6a0112072c0350d86039403e8c9481cb00d46698d7100e102be31e8a06806b35c405786a3001604fc418880100be048c0728c15191629940e285b10b6600d42b984c10d7a399c802863513690396361806b027e20c4400805f0c7a2acc56e8e99140d02be75d8069015e2b74570825915ad02be034805f015e038631e8a64815f02bc09f8831100218f460a81c5235a31ca057c63d1915021e90492fc80df3e0c6a4843b1f15017e09280af00be021c03780708183014c25c406f80de022c034407f81c603b40828c5880df021c02f8b9b1d760e945ed405f80be00bc034800500de2bd475d83a5160501be037805f005e01a4057807f013b187c8db8403008901fe85188290efe3aec03f83a51ac501fe50f89c716fd01be667805e80db187c04e405f815e017c03680450c3e01ec31e8a9b140e1e24565406d80fe01ec31e806c80bf02bc00280e1008a017c060806e81c3187c03d80d1812e01ba060c0971a5902be0438c95015e2e6453280a1814202ee3d686f2815f001459e409d80be0112043c5330a6a01140028365010e02745978b3d1eba2cec052c14500f902760438535008a02740528c73173202ec53240a580fa14d4022808706ca3d7406980a50c7a2b5a052c1450c7a2b7a04ec3650a5a312c7ae8c5718aa32b40a28068810f14b400280bf14c62e5400880bb18dd01261458656808b012429980af013a021c0028b1d064a01249378044813b0124043809d000a0c9402480c5008a234204ec6231a49021e02480c122ce021c5f780a5146202745fb829301a22eac07888cc81bb037437c40d18526021c31e8ebb1559029604382930c7a057c55640878526021c04e83b50c7a2b1c75d8420810f030404e839d0526012431e80a5010e2a52060c0af00920a4c31e88db158102be05788db009102be024809d03122b1c2968533119a2ae455f80490c620a4c32088e50bad02769378048812f02543ba40759fc612f2024c18900ea0c948fe8097008a012409f88290efe002c351816f04160c3c175839e812f012403a800515063aec04e8b23012e04945854097872e2bfa03ac2930c7a01240028075012e02bc060800b01a201240028075012e02bc060800b01c20ed4044842081c3088c068c39d158d0306024816f0416001404b80af04462a0c4838774815f0a4c57980a500161b742b3884f015e18f43568a951052469c3bf812f16ad02be483800a812f0a4c04b80e10092001404b80a5013b333c005409780ea0ed40248293000a025c00586e700020e7470c409782de4b9c10582230c2e1dd431e8a8280eb0a4c31e8049000a01d434686af0092001403a88290efe025c10582231aed025e414877f0092056c002807523fa17740b783fd0016025c04e8ac7157218941d28175154102760b785dd10521dfc0af809d1462144c00e409d87da01240b7802f10521f54044815f01d60e9451488571769025e5418b231d760e9457f4075814a00bc5b2404980920a4c03a811b148d020e2b8816f081208a410c8895128501d608c8bbf012e0a4a031c2b70295013e7f18e24801741ac005404d8ae2020c81b8194800f15c412d8635000d002e00588c4808315c40a480750706013c0cc903704b60be201dc0830ae2053403a8383109a0a1c1b8803b005900fe31e8aa2802b194c658400b8016005436e8160802b002c00a803f00820134031407b800a34b2031c56f00dd01362b79225005e18f45528393156501060058015007e00bc2b78b99182a48941c98bd8807f00542b78053000a00fc0209241004a013403d809d04163a8483580af00c5027692080c10bb901ee02680150c2e10040028025248215bc379820b20d6018a026c02f002a04c40b84041805e00fc00a8041021e05c2020c03f0c7a010430b861f0c32100486d8ac0808300540268005007e15bc02986ab10521f5420a83ed0bba082c75080af01a20102026c0150d161a344ec4015802a00fe912800a802b2414005856f00a647f469d81df010601ec730804d13e9002e835800b0dba023c0028ec70ae604a409f88272016048c00a863d007e02745418a8d25122a1a04ec9c7141628149448a00807f005431e800b0dba023c7638573025204fc413900b0ade2b2c5678ac920d63ce4818816c802b002c36e8ec70ae604a409f8827201615bc00a8c5718ca313c83584e520620a4a00ac00b0dba3b1c2b98129027e209c805801514e6297429892890525005600280250016048c4e3400b8dba023c00281eb20d6014c04e91fd0ad215bc2d5803f2482009436a85730b321db435788290016315c5cc921f026d002e357882f0f7a20a43f587d50efe209c35480a708ce12341f684150302005400540a7a28a3ed4627403f83d600fc047856f000a1b0c035861f014e))) (q (q (ReplayFast.packedGroup 6 0x129c209858c81a31aa4050853681633a5c3b580e32132172409c8bd7061e41bc17880cf01aa1cfc0c8404780d2175c02383ed1b9e00bc01b8067a3fa406403380fb06de07fc43a86f8815f3ac45c240738d0e02fc039878b005e15cc49d40ab99ce3852052c22300d102866d187e68107380c2578fc68103175c034804500da09843b540078812368c6c980831b9211cc2618d011afe001c310406d843e32fa034c081005e17741f6816f00da057c3798dcf02fa0284379816f008a17741f68081005e373c04888311002209c7e288290fd6001403686a9014a004485480f7133a01a470840a582de25541ce817081431bcc0b785dd07da02040178dcf00da057c05040918016428c67186ac810305bc00583450de61ab40b7800b00da057c08492af0c7e1bcc02280810122255400880a518d63dc462740a58022002c31e84c907d60944564409180160b22040c8290faa05bc00585d900ce11d4036815f02120c8c103808109be27a2040d2af1c0237ea036c005010202448fe85d9047e05bc00585dd07fa1cb404a802f1d761bcc1f686b11052209c41887d50fd63f14400863d082a2a5c56a806d073a0044046801c812b159403392af050e21d4700409181021bcc0b7800b0bba0fb404a86b110521f54048802f082a05ec31e80a515a902460b7800b01221762052c3a51545028600583ea812b47f42ec823f0bba0ff40b7800b012a00bc022800501021bcc1f686b110521e3c3ea841500021af41a48271012e42a400883cd0591025e5968a571d0a2f3a04ac56500ce4abc13f85fb005a21d406e888081030114379816f0d52001407b800b249a1ab4413900b10521f540b7800b0bba0fb42ec86f30102294c0a180918c4e1592040c6f30bb2271c313816f001631ac2b28c65005e01fe9538c4e80fb158c017407b8ce61a1c346830f15f901c60058b2d1dfe2e22036c00b152e2a144518ad500d23712035c055005d01a61d28579136646541d583a90c8a045408387c90e8206448d9854109d611a2030c1fd10c100de0178037008e17648fe8475255e019c0ff8875237e12fc3668620806f00bc00986bd006b011c2ec891b08ea26447a98158805f00d401b802f00c214cc608406180c2011401a8037005e30546038069014a304a034c035006e3054009806c806b00bc90e803480c314d40174037806e0e7403e802e806f00dc5cc80350c7a057c54d405f8c36011201bc02f1cda00dc02f806100d2236c0174069805e03a40178add115e01a456b814501f90186669802e80bf18f401bc02f0c6200dc0178f5301f22734017869f006a0c042eb8047217a1f1a01bc02f0d8601f2017c02f006a057c01b806d182900de01b815b23fa00d4030805f02de17741fe800b00d20e5c0ba8bd880bf00dc02f8061173204fc414877f006a001459e815b23fa082c84c831517b2038c1c1812900d6315c1a880711f82011465f8d370a6d01c609f88290faa0fb44ac406b84321644959406180be00dc0ad91fd006a057c030806b04160864038800b0b2218f454d813f0d4620a47c8868280e301ac105805f00c201a431e803702b647f401a815f153604fc091882925061dfc552830f0cee04a456b8adf0f6e01140ba83f91f8101ae01b815b23fa00d40af816f0bba0ff400580690c7a0e5c0ba8aa480c300d40af807a80bf00dc01a815f000a0e74034806b001605bc105805f0c3e18f43ba8a8880bf00dc0b7820b016100be0388037024a00bc034805f00c22f641d28b9880bf017c030c037006a39dc092807f01a200dc0178069214620c4400882f0f7a20a43bf803512aa049473b8687076a059431e8add15362b2c8358eff1c2203bc022820b0f1613242ee85850b660fb4030845080ff027401b405f806e04945cc80bb006e00bc01a81251732056c8fe87750416372c2ee857100be0b841fe81db01ea35840164071800a2cf401a8e771a59017e31b8da50c7100de64a803502be01c201ac03500be14cc01b818280bf00dc01a805f00021b743708069182e3aec1cb8bda806f020403f8095006e002c0348091140e0e5c6b88a2a8123038403fc095006e002c034839700fe315c5e28ebb012101fe778807e812b048c03f803700be28dc4e3801c810301fc01b805f010228dc0b88c1516d603b4708863d0c2e363c5594081812a025c03f80370c7a020204bc07f006e02aa04ac037001601a41ce83971d762d7203fc005167a00dc02f8b11001601a431e8a89072e3aec58140378a4e00d602f8005006a00dc60a8b3d14ca2f6403f8c951de2315c04a90990f0a0e4c419813f173101fe5ec805f182a0e5c03e4037806e00d402f800500fe2c4451b8bb1012e01a403580a1182e02bc0ae80ed01e6301a057c05f00d201ac050852d182d028602f80051622002c30f863d242a05dc5594097806e01fc02f8035176228dc0788c0680ff00dc002807f1422071401a8b03012e01a40358a19167e1b6c1c98ddd15e9025e03f8005006a0e5c581407f806a00dc03f8a2b072e00d401b807f14560bbc034806b00fa299c005861f012a387a03fc1c5012e01a40358a1924de2f6c31e8ae300fe13240e28ff512be1e0a04bc097072e2f6c12c8bd0812f18f41cb88db154900de02f803501363044645839700d220e49378223191a05bc0054035806e01f401a805f073a) (ReplayFast.packedGroup 6 0x2c554406980162f8a033c00b16c1018e0058bcc80b7002c5aa405580162a72028c00b174d011e0058a3a807f002c5174035801629ea015c00b15b500960058a168047002c52f402180162952009cc690017002c6d180130fcd005e1808682802714ac005c017044600843798023138e00046c6815f00aa004c005802514c2015c52e8db70ae63a040338d98804b005c1118343016220a43ea80211cae3fe2010c0170d52008401283cd0a6d00960108017044602c4414878f00021af46c6815f001600140128ebb1b323adc017834904e2025a012c017003a088c1cb802501122f2a012c021002e088c05888271f8a022400b822300aa004c11f8bc91b6e08540128bc280430d0c00bc017064a0082012d1fd1d05005e01286f30452086410580170016048c8fe8023005600445c48687006a0c3c33c86af104e3ab47e28e83005d00d60128123001642545c4402b804a46dc1f6802b0f061e143ed8833085900ae01286f3041646dc1f6800b0246008c002807b061e19e44924025804a00ac09f88290faa1dfc00b80230d5200d4105830f0cf213f41f68fc10a6d00d60058017005604fc41487d501c21772015c00b07d6005c008813f104e402c00591fd024a41ac094815b02d20e5c0228073041617742ec8e6107fa00d4854802b007d00d65e5807f005705d404a802e804b05f40058025153e18f45d44025804600941059283002e008c01a88490056040c017403580b6008a010c02504163ac40114017806a008c03490a310521dfc00b83251dfe082c0124017806a01a485188290efe00840118017005e14a4015820b061e0c5417882f301de04a42b4906b008a243c6e783ef07da175c0b1826104aa302c74b8063001100ae012906b1b9e011c1f6816a802f00d403490a310521dfc0ad91fd0046002c002855f00d615cc00b802b0102009410589431da20142015c02b00520402040c00b002e04a42b2406b806a01a418f86b680d300d40108023024646dc1f6809d0176294201ad06b0016008c034802100d6082c7778eb1006901ae37985dd00d6019e1f68dcf005d00d62b4804502b600d4017806714f22ea41c1812906a2243c04040678ad2011430f863d1b9e283c54f83ed070604a41a8890f1a6d00d603380910d7a189c01a406b9b960242034c023001601a4012820b00d63ac45b1406b80d200941058023001642643c28833068a1aba034c00b0042008c09f8829104e1dfc3ea900b00d22f9497e909914f2082c6ec8dcb008a328c2ee83ed14963224066801680d30494034800b156d01a600580690c7a2aaa034c13f10521dfc01190990416372c0108ff501de002c1ca82ef0f1e048c2ee863d04260fb43b78dcf06da0d44017813b126a1be2010c00b07d601a400e808d00460014034801d004200941058955212a0142034d02d104e402c035906b008a01cc1058dcb00d202bc1918475005e01fc1cb80a5179102be039820b1b9641ac022902d104e402c0058091005e01fc4ae80a5a54e276a03fc07f18c902460ab856480e701ac8358045205a20a43bf80230d0e385418786770cf20bc40398129181e03546324073a0d6011431e8129181e1edc567406b804600941058eb102f602ba034c241072e273a012cdd900d1008e05280230016001401283430446004c02a80b100d604942b28091005d01ae75d802581ba04940528005004a18f4540839714fe01ac14392e280d70014542802520d601140ad91fd027e209c7e288290fd60294011800b00e615a40948a870bde01aa06ec15b23fa0294002906b004a0114034861f0432428c31e8a8514fa01cc1ce85691502109c1d28a7e814b001435480f700160014052813f0c7a20a454887d51b320fb406e40a5800a18f4548805586860292011c0050016008c012800502be2582011c15f000a00943198023005e1a1c0af8005004a41ac0228e4d1052209c3f58fc500aa05fa011c31f0046002c00b85730579005e0a7921902be005c394815b1b3a00ac10c9027148601a47308dfb042619f484e40238016001401280bf205a20a43ea80e3005e008c2b9815b1b3a409c070c3ed01c1008e0028025004602fa071c687205a209c7e2858310521fac3ea90a92416384c16d84148123209c7e288290fd6015404883971601038620a84fd005e137c6ff40dd965a3fe459b40519dfe426402840d5827e209c805882f100e048c192841b206217cc2fb8521058608dc39a868e81a31554017401782a2164c1c18cc9002e0a140e940cf80822132058c13f00d102ae67e853d1aa1024604888db14250246055809112a61f9a055c005161e02ac51a8c0d1de20072055c15f142502461a18a1280e315bc017406f817e285c58487b51669011e0508069041600140228047012220a43bf806f0156004484c80711d622e145ac863d21522a5c6b3802e8157082c04888290efe42640408eb1170a2d641c0817a8103131469b85d504e901be034820b0142011c04888290efe4264413900b0822034403787750142002c5c48a1d16b22df41c18509098a00bc38f808080df002c04888290efe4264413900b02ca3bfc5c48b5916fa0c3c28492b7005e15cc2b18152808f011c0368069008e175410586b1105202ac07380ef01c61dfc4e380450ed603442d585b90b9202c4037813907de41bc6e78f7f019e)) (q (ReplayFast.packedGroup 6 0x1774105802a800300cc006815f00161f6c40085af0b6615e429d80011b321aec1f684fd00e600847f981c5003900d60318019241500ce005906b01f100ae84c80190629003e007800c803f022c007c6bd000100360a1863d001616ac8358077003e049404a800f013200cc04090a706c20294060800d005500ce2b0802a801f18f400f812500aa0bb4005830d012a003c6e586271c3a052410583ed1dfe3cac3be878301fa403c3ed85711fa60e240ed80ad006d007e31e80950016007c31e8669000a00f40128007006601ac83580bd062e1384079809901ce03bc34a80f7006900f60128089014a0cac05e401f828618f404480950016007c0a28007020203d405e87a10771007e1b48033003e0c5c04c401f86d2002c31e801f0416078484c846701721df48078fb70055007e31e8095001616ac2ee8dd907da01dc01580159ff20474022400b8c7a002c003815f011a0254074806b066e2554002802505de00cc0388015017a14c4215891f00b6039c0778099003e082c2ee83ed013e207a00fc00712aa001401280330c7a022403591fd21320e4c3c180550fb623a400f403580be0bbc31e80e90cbe19a439385d30ba2035c086875f0e0e0844873909902461efc3c140338c7a00ca005d1fd001600d41c38005004a3aec75c803d002100d6005863d011a0c9c2b4813f084e18f40358025012a0294043802a801718f4005814301ea025405e80351c7604a402a40358c7a002c04680990c7a042c0a180f5061a025405e80350102014c0388a590a6232fc07b81411c7a0d4402a40358d2a1b0c320862108ce02e435c85891cd1002e0a191fd00163aec02c8035007b02c404d803b80ca00f403e4035a3fa3aec01d80590ad2021401f8047072e00d2045c9fb04360dfa042cebb23fa019403d91fd00ca03b4271808508ce023c10585dd07da140c04587d2811f0c543be808ba01e1ae40704085a3fa019431b863f1cae03b427185030fa61f747e28785062203843398f5e80870ff46ef9080807715a46df80b919e218dc31d827f0076010c24b808b0059010e2b4806f012e03440218085111101966df92fd007a1df405c878d0c7609c413f918d027600ee01d80eb00de00b202ccebb00e600741cb80628017023c75d830d00220374005805909c21e0c3ed8e570a0501660058172808b03dc02f804480930d547fd80491a9601647c6811b01223e1423d8065019618da032c9e50a661aec8fd80c480b3279435d83550a66020c7ca81171f0a45d491080a9018901261aa91fd009202440328d431a8e042402c8d4080cb47f41aa8105022a3e047c4805987be0314217404993ca1aec299835524d201640418d43020a3dfc2438dd3013a02d4051806500920ba204ec1051efe121c6e98a2700cb3db414c865680b314cc1aa8ffb1afe4b5c8fe8107021e35046a4848708f632dc6a28059013a015c03285171a2633ac3e4812b025a1c646688cd51a1902762f385eb1a9a00241688e9280cb015c2c4891680b311ec6a28d490d3e0f642538059082235fc309860d049a01944228d331a1a11a40d187c3057203fa048c091021e047c6a34091825e352a03cc07d0172123203bc09101f20232027cef71f5e14f47d6404b99b239740878e4e8083357c29e8d64803300fc0768062800f001c8fe8041004e006401487c680830e0c0a3804b0c4e11cc1fe8040809b03dc4bb404b92861774206802d0e5a012c30840419b26188201dc08b013a03aa003c00700a647f41c1804d23ce0dd41b98285050e013c6c985dd016e010401d404d860e0134027c3fd081a1f1a026c30706120e0c2ee8079009a0dc4067404d8706366c6c98377009a137403b8728800f001c35086470c9a3da402740078706366c29580068293020431e807e828b01ac31e806880cf019c1884143800a009209fc5330a4e255400283cd01fa18f407d41379ad233dc68241318262046408f8d188263344408a8f22825f04647ca402f80fa02e4017404588960112091c44f0089048621b8044823f10f4022411b8876011208cc43f0089045e2228044822b1124022410f88820112084c4430089041e21c8044820b111c022410387e2011207cc4c9008903de20d804481e314e427c402f8ab200ba075c55b005d03562ae802e817311d4017409d88f200ba04bc155005d022e27a802e80df13dc017404b84060812018c04b0061016e3508e30802f1a9400b402581f23aec012809700b50096075802502ca03e475d8dbf017200bc045808f00dd022e012816501f203ac75d8dbf017200bc3f587fd0116023c05f408b81aa022c04e85810049022e07c83cd017e03c4045805a804b00940af80f8812f025c07c80f1017e0f341cb809c81e303e407b8ebb012e057c01280f101a9040605281c50111019e17782ed00cd002e0058a6a80df002c037400d8016003205ec00b0179024e00580928067002c01940fd80160ce207dc00b04410266005809881f3002c73140f580163942075c00b11e503a600588b881cb002c62840e38016321a070c00b17a903760058c7c81ab002c59a40cd80162eca05dc00b183502c60058a6e815f002c53b40a58016283204ec00b162d025e0058b08812b002c569409180162bb2046c00b15d102260058ab48103002c577407f8016329a03dc00b17cd01ce0058c6c80d7) (q (ReplayFast.packedGroup 6 0xc09380d9248e0014136800f0c0e0052007c06104d900366bf800a800b000c837906b1fc647f4002842b22ea00a41f381271a5e03546bf8012800741ac007802b0032000c0088017001a1aec123801d1afe020c48d8d35002a006c4a1401d800600747f1800d0c1218da00ec02b0015000e015801d0016003c111802b0032063c001401d801e088c015818b0862002413640038006106200dd299108a04e2001c0c3000500060248000802f28fc00040159c2e0002008c69d0001000e00182e88013000c4b7400786ce0002002c0a3016601d2001c00106c6000429a8001003200240018011005a00140df8125004643a43428015170a313c6328c6b0afe16c41d287ff17963bf43f1800700f9005600080d3003200240018011005a005a001c001000a04cc01186310006006c02b805f002a00bc72140158002000c06986310072005200dc0010c62007c00281bf0042000400180d30c6200140998019004600bc01b884b0035000e0008631000a009400f81bf024a00640168003076a007401082ab17420bb47858312804315fc2d887fd0e7a175a00ec0010c620494012800314ba2e3c176801d07da00ca00fc001024a00b401280030c6200741f6801f14f200d45d4401f8002008c00e922107da034c3188005026600640168015005e327463f801b80be03dc7294015800a06fc00180f910b6005200bc3eb0012006c4ed40058042001400b8001001200b46358125170a0e9411e8efd1795001600080090dc622d400b89db0002001400b80090dc622d401683eb00370024011801f12b9005e00080050dc622d4011802d004a00ac9118685003600545398a5d002e29e200ac02501f20bfc0118025002a18f4505401b8002001400d802b24461a1437188b5024a008c016800310ae38bc3ea82ed0ffa009c07c863d0b5e2a642bf8a9e804f2ea45d18017171d006e105800f80561762002c00100120064016802500060ed40178011055618c48748685004e003c28287d32016001409c81130066049400c8023000619e41768b8b16e61482002c001005e002400c80110c62009c00785050fa6402c09290e923fa1a140168025076a0aac0118003000a26ac00d842f04de04c410580311c5e031c33c82ed17162dcc4238520801f008c012800500120fb40848117001e34ac66e4027800218c4017812500460094013801b04de082c010802d004a0ed400c82ab0012004401781250046000c2828e2f0fb20bb43de8b8b173e01145d040278046009c0258e5d19b248840828e4680730fb42eb40378c7a2b9a01ac2ed00673c2c717402f827e00b4012800300120ed400880ed0555009e000801d08f600b40138f5d0c41009e0008025003a121474d84b080370014004801b004e0442016d26b000100ae3188000804b48740004003a0d6000a011d1670001000e00091670006034c0004003800a00240018b2516522cac0118b2d003e006405f4023995a0002001c001195a000c010c3ed0039007e07c8560803b000431885d68007001400c8003017d006629980008007000c0028b3716a62d3c07c80148007001400188ef0309000e31f80030c6d005e2bf804c801f003c08a8109023e353a007c00f1aae04846ae40138026005c00c801d020a0104681401d9f3a14f47754019822a04240554017802e04540848d54802f35940828fa0802704dc1348117009d003e08b81191f35002e0488d430122002c7c6400d80021a74311896d1c35002e08a8f8880030004004c52b0141001e07b8db08007119c70280b880030004005801301c6138406d8569001e00642ee800302921624003863f195e20fc3f5853f08ce124c246800d09a5001e000800b0026038c06d800f000605242c484c30c6e119c05387ed0fc6001c35e86e50176024c1ce806900a20c041ba8009002e026429880f70a11002606f80f0800f000400980e301b6000c3f687d70ad2138427f8001027e024c034800724ee03ea001c0db00a61b743698005004a00642ee820b0bae185c000800b0026038c06d800f09c218fc3268255013214c434a80f700da058c130800309ae14743be81930fc9000e00080e30026162c2c38f7f1eda00246a1810300050066000800b0026038c06d800f07da3fe43e9900f0032119c05386b90ae601fc029879e8033000407183ed0026100c7fc87d31f8a002c06d800f0c6e18fc00c8007195e01fc00280530c8e009407d8099240e1e7c07b89a6803318dc31d82cf0002038c1f6801308063fe43e9900b07fa002c06d800f23be0c8c2ec8027040e03c47008e370132014c07b85090291003e2b491fd00e202e400781490c6e18ec1f683fd081a1a4431f82711ff21f4c7e2878d0d8e15cc01780d1027601bc016828700d2024c8c683270049003e05c86370c760b3c03e85dd00f2124c8ef800d800e381a005c15f23fa00040098ebb000a02bc034803b00490006006800b0b5647f46df801f001e000403e80b90d8218dc31d8043005a01bc06884bf0d9a00e2000c00d000a00940af8ebb001600cc0008063003200fc01a8e8d0fba1f5403d87850ffa16bc9608573019a48cc0334001801600cc0008fa901ca0034005803300023ea4002802502be138c01180c902690006019800d000a00940af8ebb0016119c31d827100021e4c3c1918d027a14f401090fd07da) (ReplayFast.packedGroup 1 0x7000641ac01580008007000c1118dcb00560172001c01900560014835800d00060024513800a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34039 : (runProg 6 (evenMask 217) (s34039,get4 s34039 0) p34039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h31 h46 h54 h64 h68 h76 h84 h102 h107 h108 h114 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34039 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z4925,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1749 102),(R Z5614 u120 120),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2647,(R Z7058 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4102,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u117 Z1058 117),Z5195,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1957 102),(R (R Z5808 u107 107) u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2963 121),Z7219,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z478 76),Z4322,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1274 121),(R Z5331 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6773 u68 68),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3339,(R Z7413 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z686,(R Z4502 u120 120),Z686,Z686⟩,⟨(R u126 Z1535 126),Z5466,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2408,Z6895,Z2408,Z2408⟩,⟨Z3566,(R Z7743 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z902 84),Z4959,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1787,Z5667,Z1787,Z1787⟩,⟨(R (R Z2689 u20 20) u50 50),Z7096,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨(R u71 Z321 71),Z4207,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,Z5223,Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R Z5866 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3055 121),Z7265,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4367,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1339 u122 122),Z5361,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2213 u44 44),(R (R Z6808 u28 28) u68 68),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3386,Z7471,Z3386,Z3386⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4579 u120 120),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u31 Z1563 31),(R Z5491 u120 120),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨(R Z2449 u107 107),Z6918,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3616,Z7809,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),Z4994,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1828,Z5692,Z1828,Z1828⟩,⟨Z2830,(R Z7134 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z369 71),Z4254,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5253,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2030,(R Z6729 u68 68),Z2030,Z2030⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7300,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z618,Z4419,Z618,Z618⟩,⟨(R Z1392 u95 95),Z5396,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6840 u28 28) u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3446,(R Z7590 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z761,(R Z4619 u107 107),Z761,Z761⟩,⟨Z1652,Z5531,Z1652,Z1652⟩,⟨Z2489,Z6964,Z2489,Z2489⟩,Z3661⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4058,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1011 84),(R Z5028 u107 107),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u108 Z1858 108),Z5772,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2884,Z7173,Z2884,Z2884⟩⟩,⟨⟨Z436,Z4288,Z436,Z436⟩,⟨(R u84 Z1213 84),(R Z5289 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2086 57),(R Z6748 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3302 126),(R Z7355 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z650,(R Z4458 u120 120),Z650,Z650⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5429,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u126 Z2380 126),(R Z6871 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,Z7630,Z3498,Z3498⟩⟩,⟨⟨Z800,Z4666,Z800,Z800⟩,⟨(R u65 Z1692 65),Z5579,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z7028,Z2613,Z2613⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z859 u113 113),Z4930,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u114 (R u102 Z1755 102) 114),(R Z5620 u107 107),(R u114 (R u102 Z1755 102) 114),(R u114 (R u102 Z1755 102) 114)⟩,⟨Z2658,Z7068,Z2658,Z2658⟩⟩,⟨⟨(R u102 Z292 102),Z4114,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1070,Z5200,Z1070,Z1070⟩,⟨(R u102 Z1965 102),(R (R Z5815 u107 107) u120 120),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u57 Z3020 57),Z7225,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4335 u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1280 121),Z5338,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,(R Z6780 u68 68),Z2171,Z2171⟩,⟨Z3353,Z7420,Z3353,Z3353⟩⟩,⟨⟨Z693,Z4508,Z693,Z693⟩,⟨(R u126 Z1542 126),Z5472,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2413,Z6900,Z2413,Z2413⟩,⟨Z3574,(R Z7749 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4967,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1803,(R Z5672 u107 107),Z1803,Z1803⟩,⟨Z2700,Z7102,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z326 71),(R Z4218 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1119,Z5233,Z1119,Z1119⟩,⟨(R u7 Z1996 7),(R Z6713 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z7272,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z573 76),Z4382,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u31 Z1353 31),Z5377,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u108 Z2282 108),(R Z6813 u68 68),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3413,(R Z7491 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z720 7),Z4587,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u31 Z1571 31),(R Z5507 u120 120),(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R Z2453 u107 107),Z6925,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3632,Z7830,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3915,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),Z5001,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1837,Z5707,Z1837,Z1837⟩,⟨(R Z2849 u53 53),Z7149,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4262,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),(R Z5268 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,(R Z6733 u68 68),Z2047,Z2047⟩,⟨Z3242,Z7327,Z3242,Z3242⟩⟩,⟨⟨Z628,Z4430,Z628,Z628⟩,⟨(R u76 Z1423 76),Z5402,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2325,(R (R Z6845 u28 28) u68 68),Z2325,Z2325⟩,⟨Z3454,(R Z7595 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z4631,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R Z1656 u95 95),Z5546,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u108 Z2498 108),Z6969,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3670⟩⟩,⟨⟨⟨Z194,Z4067,Z194,Z194⟩,⟨(R u84 (R Z1019 u68 68) 84),Z5035,(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5786 u120 120),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u54 Z2894 54),Z7189,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z457,(R Z4302 u120 120),Z457,Z457⟩,⟨(R Z1232 u120 120),Z5296,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2099 57),(R Z6753 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3317,Z7370,Z3317,Z3317⟩⟩,⟨⟨Z654,Z4466,Z654,Z654⟩,⟨Z1447,(R Z5434 u107 107),Z1447,Z1447⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6881 u68 68),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3505,Z7668,Z3505,Z3505⟩⟩,⟨⟨Z804,(R Z4699 u120 120),Z804,Z804⟩,⟨(R u65 Z1703 65),Z5588,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z7035,Z2620,Z2620⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z887 u20 20) u50 50),Z4944,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1765,Z5625,Z1765,Z1765⟩,⟨(R Z2662 u113 113),Z7077,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u7 Z310 7),Z4190,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1082,Z5207,Z1082,Z1082⟩,⟨(R (R u102 Z1974 102) u118 118),Z5830,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u57 Z3030 57),Z7243,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z491,Z4343,Z491,Z491⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5344,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2200,(R Z6786 u68 68),Z2200,Z2200⟩,⟨Z3372,(R Z7445 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z700,Z4558,Z700,Z700⟩,⟨Z1547,(R Z5479 u107 107),Z1547,Z1547⟩,⟨Z2427,Z6906,Z2427,Z2427⟩,⟨Z3593,(R Z7754 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z928,Z4979,Z928,Z928⟩,⟨(R Z1816 u107 107),(R Z5678 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u114 (R u84 Z2707 84) 114),Z7113,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨(R u71 Z330 71),Z4226,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1128 u118 118),(R Z5238 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2012 71),(R Z6718 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7278,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),Z4391,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1365 u28 28),(R Z5385 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6824 u68 68),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3424,(R Z7526 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z733 71),(R Z4595 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u31 Z1578 31),Z5513,(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6933,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3644,Z7852,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3935,Z88,Z88⟩,⟨(R u84 Z997 84),Z5016,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1844 u44 44),(R Z5759 u107 107),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u117 Z2864 117),Z7155,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4268,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R Z5274 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2055 u8 8),(R (R Z6738 u28 28) u68 68),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z3258 u125 125),Z7336,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z635,(R Z4435 u107 107),Z635,Z635⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5415 u120 120),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2336,(R Z6857 u68 68),Z2336,Z2336⟩,⟨Z3470,Z7609,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z785 76),Z4643,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1663 1),(R Z5551 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),Z6989,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4082,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z5041,Z1023,Z1023⟩,⟨(R u102 Z1902 102),(R Z5791 u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2940 57),Z7195,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4307,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1244 57),Z5313,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2117 121),(R Z6758 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3322,Z7378,Z3322,Z3322⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4480 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1490,Z5446,Z1490,Z1490⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6886,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3524,Z7707,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),Z4706,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1727,Z5593,Z1727,Z1727⟩,⟨Z2632,Z7042,Z2632,Z2632⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 (R u84 Z894 84) 114),Z4952,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1771,Z5645,Z1771,Z1771⟩,⟨Z2671,Z7084,Z2671,Z2671⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4199,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u54 Z1092 54),(R Z5213 u107 107),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u7 Z1981 7),Z5837,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),(R Z7251 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4359 u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1331,(R Z5354 u107 107),Z1331,Z1331⟩,⟨Z2208,(R Z6791 u68 68),Z2208,Z2208⟩,⟨Z3380,(R Z7450 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z704,Z4570,Z704,Z704⟩,⟨(R u31 Z1558 31),(R Z5485 u120 120),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2437,Z6911,Z2437,Z2437⟩,⟨Z3609,Z7800,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z4984,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1821,(R Z5684 u120 120),Z1821,Z1821⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7122,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4245,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5248,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u71 Z2019 71),(R Z6724 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3119 u122 122),Z7293,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4411 u120 120),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R Z1388 u95 95),Z5390,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2295,(R Z6833 u68 68),Z2295,Z2295⟩,⟨Z3430,Z7581,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4611 u107 107) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5524,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2485 108),Z6946,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1003 84),(R Z5021 u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u108 Z1849 108),Z5766,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2876 u120 120),Z7161,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4279 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z5280 u107 107),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u102 Z2069 102),(R Z6743 u68 68),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R Z3263 u95 95) u125 125),Z7341,(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨Z644,Z4442,Z644,Z644⟩,⟨(R u76 Z1432 76),Z5421,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2345 u125 125),(R Z6864 u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3488,Z7616,Z3488,Z3488⟩⟩,⟨⟨(R u76 Z795 76),Z4654,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u1 Z1672 1),(R Z5563 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7017,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4090,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,(R Z5055 u120 120),Z1051,Z1051⟩,⟨(R u117 Z1914 117),(R Z5797 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2947 57),(R Z7205 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4314,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1265 121),Z5322,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2131 u107 107),(R Z6764 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3327,Z7396,Z3327,Z3327⟩⟩,⟨⟨Z680,Z4487,Z680,Z680⟩,⟨(R Z1498 u125 125),Z5452,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2404,Z6890,Z2404,Z2404⟩,⟨Z3548,Z7718,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z825 1),(R Z4727 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u114 Z1741 114),(R Z5608 u107 107),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2638,Z7048,Z2638,Z2638⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z4927,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u114 (R u102 Z1750 102) 114),Z5615,(R u114 (R u102 Z1750 102) 114),(R u114 (R u102 Z1750 102) 114)⟩,⟨Z2649,Z7061,Z2649,Z2649⟩⟩,⟨⟨(R u102 Z288 102),Z4103,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u117 Z1062 117),Z5196,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1959 102),(R Z5809 u107 107),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7220,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z479 76),Z4324,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1276 121),Z5332,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6774 u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3341,Z7415,Z3341,Z3341⟩⟩,⟨⟨Z687,(R Z4503 u120 120),Z687,Z687⟩,⟨(R u126 Z1536 126),Z5468,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2409,Z6896,Z2409,Z2409⟩,⟨Z3569,(R Z7745 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3841,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u114 (R u84 Z903 84) 114),Z4961,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1788,(R Z5669 u120 120),Z1788,Z1788⟩,⟨(R u114 Z2694 114),(R Z7097 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z322 71),Z4213,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1110,Z5225,Z1110,Z1110⟩,⟨(R u7 Z1992 7),(R Z5867 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3057 121),Z7267,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4371,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1340 u122 122),Z5362,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u108 Z2279 108),(R Z6810 u68 68),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3388,Z7472,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z714 7),Z4582,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u31 Z1564 31),(R Z5500 u120 120),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2450 u107 107),Z6919,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3618,Z7810,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),Z4997,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1830,(R Z5699 u120 120),Z1830,Z1830⟩,⟨Z2832,(R Z7135 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z370 71),Z4255,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),(R Z5255 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2035,(R Z6730 u68 68),Z2035,Z2035⟩,⟨Z3211,Z7313,Z3211,Z3211⟩⟩,⟨⟨Z620,Z4422,Z620,Z620⟩,⟨(R Z1393 u95 95),Z5398,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6841 u28 28) u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3449,(R Z7591 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z768,Z4622,Z768,Z768⟩,⟨(R Z1653 u95 95),(R Z5542 u107 107),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R u108 Z2491 108),Z6965,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4059,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u84 Z1014 84),Z5029,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u108 Z1861 108),Z5773,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2885,(R Z7178 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z440,Z4294,Z440,Z440⟩,⟨(R u84 Z1219 84),Z5290,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2089 57),(R Z6749 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3303 126),(R Z7356 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z651,(R Z4459 u120 120),Z651,Z651⟩,⟨(R u84 Z1438 84),Z5430,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6872 u68 68),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3500,Z7631,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z801 76),Z4667,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1694 65),(R Z5584 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2616,Z7029,Z2616,Z2616⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3795,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,Z4932,Z864,Z864⟩,⟨(R u102 Z1756 102),(R (R Z5622 u107 107) u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2659,Z7069,Z2659,Z2659⟩⟩,⟨⟨(R u102 Z293 102),Z4115,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1076,Z5201,Z1076,Z1076⟩,⟨(R u102 Z1968 102),(R Z5820 u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z3021 57),Z7231,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z483,Z4338,Z483,Z483⟩,⟨Z1282,Z5340,Z1282,Z1282⟩,⟨(R u108 Z2173 108),(R Z6782 u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3355,Z7421,Z3355,Z3355⟩⟩,⟨⟨Z695,Z4510,Z695,Z695⟩,⟨(R u126 Z1544 126),(R Z5474 u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2414,Z6901,Z2414,Z2414⟩,⟨Z3579,(R Z7751 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z908 114),Z4971,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1813 u107 107),(R Z5673 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u84 Z2701 84),Z7104,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4219 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1124 u118 118),Z5234,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1997 7),(R Z6714 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7273,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4383,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1355,(R Z5379 u120 120),Z1355,Z1355⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6815 u68 68),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3415,Z7494,Z3415,Z3415⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z4590 u107 107),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u31 Z1572 31),Z5509,(R u31 Z1572 31),(R u31 Z1572 31)⟩,⟨Z2454,Z6926,Z2454,Z2454⟩,⟨Z3633,Z7831,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3919,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R Z5012 u107 107),Z958,Z958⟩,⟨(R Z1839 u44 44),(R Z5753 u107 107),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2850,Z7150,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z392 1),Z4263,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),Z5269,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2052 u8 8) u38 38),(R Z6734 u68 68),(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,⟨Z3243,Z7329,Z3243,Z3243⟩⟩,⟨⟨Z629,Z4431,Z629,Z629⟩,⟨(R u84 Z1425 84),(R Z5409 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2330,(R (R Z6846 u28 28) u68 68),Z2330,Z2330⟩,⟨Z3456,(R Z7596 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z782 u8 8),(R Z4639 u120 120),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R Z1657 u95 95),(R Z5548 u120 120),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R u108 Z2499 108),Z6975,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4071,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 (R Z1020 u68 68) 84),Z5037,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R Z1897 u53 53),(R Z5787 u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2897,Z7191,Z2897,Z2897⟩⟩,⟨⟨Z458,(R Z4303 u120 120),Z458,Z458⟩,⟨Z1235,Z5305,Z1235,Z1235⟩,⟨(R u57 Z2100 57),(R (R Z6754 u28 28) u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3318,Z7372,Z3318,Z3318⟩⟩,⟨⟨Z657,Z4467,Z657,Z657⟩,⟨(R u31 Z1461 31),Z5435,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u126 Z2390 126),(R Z6882 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3517,(R Z7689 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z808,Z4702,Z808,Z808⟩,⟨(R Z1706 u113 113),(R Z5589 u107 107),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2623,Z7038,Z2623,Z2623⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z888 u20 20) u50 50),Z4945,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1767,Z5627,Z1767,Z1767⟩,⟨(R Z2663 u113 113),Z7079,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u7 Z314 7),Z4191,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u54 Z1083 54),Z5208,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5831,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z3031 57),Z7246,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z493,Z4350,Z493,Z493⟩,⟨(R (R Z1312 u28 28) u58 58),Z5345,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2202,(R Z6787 u68 68),Z2202,Z2202⟩,⟨Z3373,(R Z7446 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z701,Z4559,Z701,Z701⟩,⟨(R u31 Z1554 31),(R Z5480 u107 107),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2429,(R Z6907 u28 28),Z2429,Z2429⟩,⟨Z3595,(R Z7760 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,Z4981,Z932,Z932⟩,⟨(R Z1817 u107 107),(R Z5679 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u114 (R u84 Z2708 84) 114),Z7115,(R u114 (R u84 Z2708 84) 114),(R u114 (R u84 Z2708 84) 114)⟩⟩,⟨⟨(R u71 Z331 71),Z4227,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,Z5239,Z1129,Z1129⟩,⟨(R u71 Z2013 71),(R Z6719 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u108 Z3103 108),Z7285,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4394,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1369,(R (R Z5387 u107 107) u120 120),Z1369,Z1369⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z6829 u28 28) u68 68),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3425,Z7559,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z736 71),(R Z4602 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u31 Z1579 31),Z5519,(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6936 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3939 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),(R Z5018 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1845,Z5761,Z1845,Z1845⟩,⟨(R u117 Z2865 117),Z7156,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4274,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,Z5275,Z1182,Z1182⟩,⟨(R u102 Z2057 102),(R Z6740 u68 68),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R (R Z3259 u95 95) u125 125),Z7337,(R (R Z3259 u95 95) u125 125),(R (R Z3259 u95 95) u125 125)⟩⟩,⟨⟨Z637,(R Z4436 u107 107),Z637,Z637⟩,⟨(R u84 Z1429 84),(R Z5416 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2339,(R Z6858 u68 68),Z2339,Z2339⟩,⟨Z3471,Z7612,Z3471,Z3471⟩⟩,⟨⟨Z788,Z4646,Z788,Z788⟩,⟨(R u1 Z1666 1),(R Z5554 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),(R Z6994 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4083,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R Z5048 u120 120),Z1044,Z1044⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z5793 u107 107) u120 120),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u57 Z2941 57),Z7197,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4308,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1245 57),Z5315,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2119 121),(R Z6759 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3323,Z7380,Z3323,Z3323⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4482,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1495 u95 95) u125 125),Z5447,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2401,Z6887,Z2401,Z2401⟩,⟨Z3545,Z7709,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z819 1),Z4707,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1734 u38 38),(R Z5595 u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2634,(R Z7043 u28 28),Z2634,Z2634⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z897 114),Z4954,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1773,(R Z5650 u120 120),Z1773,Z1773⟩,⟨Z2672,Z7088,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z318 71),Z4202,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1104,Z5214,Z1104,Z1104⟩,⟨(R u7 Z1984 7),Z5845,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3045 121),(R Z7252 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4362,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1336 u122 122),Z5355,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2209,(R Z6795 u68 68),Z2209,Z2209⟩,⟨Z3382,Z7461,Z3382,Z3382⟩⟩,⟨⟨Z705,Z4571,Z705,Z705⟩,⟨(R u31 Z1559 31),Z5486,(R u31 Z1559 31),(R u31 Z1559 31)⟩,⟨Z2441,Z6912,Z2441,Z2441⟩,⟨Z3610,Z7801,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),Z4989,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1822,Z5685,Z1822,Z1822⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z7123,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4246,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R Z5249 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z6725 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3202 126),Z7294,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z599,Z4414,Z599,Z599⟩,⟨(R Z1389 u95 95),Z5392,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2306,(R Z6834 u68 68),Z2306,Z2306⟩,⟨Z3441,Z7585,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z749 71),(R Z4614 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1643,Z5525,Z1643,Z1643⟩,⟨(R u108 Z2486 108),Z6954,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3963 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1005 84),(R Z5024 u107 107),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1850,Z5767,Z1850,Z1850⟩,⟨(R u54 Z2879 54),Z7164,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u65 Z428 65),Z4282,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1205 u8 8) u20 20),(R Z5283 u107 107),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R u102 Z2071 102),(R Z6745 u68 68),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z3291 126),(R Z7343 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z646,Z4443,Z646,Z646⟩,⟨Z1433,(R Z5422 u107 107),Z1433,Z1433⟩,⟨(R Z2346 u125 125),(R Z6866 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3489,Z7618,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z796 76),Z4655,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1674 1),Z5564,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7019,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3713⟩⟩,⟨⟨⟨Z247,Z4091,Z247,Z247⟩,⟨(R u117 Z1053 117),Z5056,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1951 102),(R (R Z5799 u107 107) u120 120),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7208,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z472,Z4315,Z472,Z472⟩,⟨(R u121 Z1268 121),(R Z5324 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,(R (R Z6769 u28 28) u68 68),Z2136,Z2136⟩,⟨Z3328,Z7398,Z3328,Z3328⟩⟩,⟨⟨Z683,Z4494,Z683,Z683⟩,⟨(R (R Z1499 u95 95) u125 125),Z5453,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2405,(R Z6891 u28 28),Z2405,Z2405⟩,⟨Z3550,Z7724,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z827 1),Z4730,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1743 102),Z5609,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2644,Z7051,Z2644,Z2644⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z4928 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u114 Z1752 114),Z5616,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2656,Z7063,Z2656,Z2656⟩⟩,⟨⟨(R u102 Z289 102),(R Z4110 u120 120),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u117 Z1064 117),Z5198,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1961 102),(R Z5810 u107 107),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z3018,Z7222,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z480 76),Z4330,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1277 121),Z5333,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6777 u68 68),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3351,Z7416,Z3351,Z3351⟩⟩,⟨⟨Z689,(R Z4504 u120 120),Z689,Z689⟩,⟨(R u126 Z1539 126),(R Z5470 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2411,Z6898,Z2411,Z2411⟩,⟨Z3570,(R Z7746 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),(R Z4963 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1790,Z5670,Z1790,Z1790⟩,⟨(R u114 Z2695 114),Z7099,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u71 Z324 71),Z4214,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,Z5227,Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5868,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),Z7269,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4374,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1341,(R Z5373 u107 107),Z1341,Z1341⟩,⟨(R u108 Z2280 108),(R Z6811 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3390,Z7474,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),Z4583,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u31 Z1566 31),Z5501,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2451,Z6920,Z2451,Z2451⟩,⟨Z3619,Z7815,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3899,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z948 84),(R Z4999 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1831,(R Z5705 u120 120),Z1831,Z1831⟩,⟨Z2833,Z7145,Z2833,Z2833⟩⟩,⟨⟨(R Z386 u68 68),Z4258,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5256,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2036,(R Z6731 u68 68),Z2036,Z2036⟩,⟨(R u31 Z3231 31),(R Z7322 u28 28),(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨Z621,Z4423,Z621,Z621⟩,⟨Z1421,(R Z5400 u120 120),Z1421,Z1421⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6842 u28 28) u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3451,(R Z7592 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z774,Z4623,Z774,Z774⟩,⟨(R Z1654 u95 95),Z5543,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2495,Z6966,Z2495,Z2495⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4062,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z5033 u120 120),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R Z1867 u68 68),(R Z5780 u120 120),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2888,Z7180,Z2888,Z2888⟩⟩,⟨⟨Z446,Z4295,Z446,Z446⟩,⟨(R u84 Z1220 84),Z5291,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2095 57),(R Z6750 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3306 126),(R Z7357 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z652,Z4462,Z652,Z652⟩,⟨(R u76 Z1439 76),Z5431,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2384 126),(R Z6875 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3501,(R Z7646 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z802 76),Z4670,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1698 65),(R Z5585 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2617,Z7030,Z2617,Z2617⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3818,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z869,Z4935,Z869,Z869⟩,⟨(R u114 (R u102 Z1757 102) 114),(R Z5623 u107 107),(R u114 (R u102 Z1757 102) 114),(R u114 (R u102 Z1757 102) 114)⟩,⟨(R Z2660 u113 113),(R Z7072 u28 28),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z294,Z4118,Z294,Z294⟩,⟨Z1077,Z5203,Z1077,Z1077⟩,⟨(R (R u102 Z1971 102) u118 118),Z5821,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u57 Z3022 57),Z7240,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z484,Z4339,Z484,Z484⟩,⟨Z1288,Z5342,Z1288,Z1288⟩,⟨(R u108 Z2177 108),(R (R Z6783 u28 28) u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3357,Z7437,Z3357,Z3357⟩⟩,⟨⟨Z696,(R Z4554 u107 107),Z696,Z696⟩,⟨(R u126 Z1545 126),(R Z5476 u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2423,Z6902,Z2423,Z2423⟩,⟨Z3589,(R Z7752 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u114 Z909 114),Z4972,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1814,(R Z5675 u107 107),Z1814,Z1814⟩,⟨(R u84 Z2702 84),Z7105,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z328 71),Z4223,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1125 u118 118),Z5235,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2007 71),(R Z6715 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7275,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4386 u107 107),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u31 Z1358 31),Z5381,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6816 u68 68),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3417,Z7517,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z723 7),(R Z4591 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u31 Z1574 31),Z5511,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2463,Z6929,Z2463,Z2463⟩,⟨Z3635,Z7835,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3923,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,Z5013,Z961,Z961⟩,⟨(R Z1842 u44 44),(R Z5756 u107 107),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u117 Z2862 117),Z7152,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4266,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z5270,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2053 u8 8) u38 38),(R Z6735 u68 68),(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨Z3245,Z7332,Z3245,Z3245⟩⟩,⟨⟨Z631,Z4432,Z631,Z631⟩,⟨(R u76 Z1426 76),Z5410,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2332,(R (R Z6847 u28 28) u68 68),Z2332,Z2332⟩,⟨Z3458,Z7605,Z3458,Z3458⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R Z4640 u120 120),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1658,Z5549,Z1658,Z1658⟩,⟨Z2500,(R Z6982 u28 28),Z2500,Z2500⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4074,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R Z5039 u120 120),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨(R u102 Z1899 102),Z5788,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2903 u64 64),(R Z7192 u28 28),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z459,(R Z4304 u120 120),Z459,Z459⟩,⟨(R u57 Z1239 57),(R Z5310 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2102 57),(R Z6756 u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3319,Z7375,Z3319,Z3319⟩⟩,⟨⟨Z663,Z4474,Z663,Z663⟩,⟨(R (R Z1472 u30 30) u61 61),Z5444,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6884,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3519,(R Z7690 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z811,Z4703,Z811,Z811⟩,⟨Z1712,Z5590,Z1712,Z1712⟩,⟨Z2625,Z7039,Z2625,Z2625⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),(R Z4949 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1768,(R Z5629 u120 120),Z1768,Z1768⟩,⟨(R Z2665 u113 113),Z7080,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u7 Z315 7),Z4194,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,Z5210,Z1088,Z1088⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5835 u120 120),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u57 Z3032 57),(R Z7249 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z509,Z4351,Z509,Z509⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5349 u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2204,(R Z6788 u68 68),Z2204,Z2204⟩,⟨Z3375,(R Z7447 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z702,Z4562,Z702,Z702⟩,⟨(R u31 Z1555 31),Z5481,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2430,Z6909,Z2430,Z2430⟩,⟨Z3596,(R Z7761 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R Z4982 u107 107),Z935,Z935⟩,⟨Z1818,Z5680,Z1818,Z1818⟩,⟨(R u117 Z2761 117),Z7120,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4235,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z5245,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R Z6720 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u108 Z3114 108),Z7290,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4402,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1375,(R Z5388 u107 107),Z1375,Z1375⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6831 u68 68),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3427,(R Z7568 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z740 71),(R Z4603 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1606,Z5522,Z1606,Z1606⟩,⟨(R u108 Z2481 108),Z6939,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3943,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1000 84),Z5019,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u108 Z1846 108),Z5763,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u117 Z2866 117),Z7158,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4275,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1191,Z5276,Z1191,Z1191⟩,⟨(R u102 Z2058 102),(R Z6741 u68 68),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R Z3260 u95 95) u125 125),Z7338,(R (R Z3260 u95 95) u125 125),(R (R Z3260 u95 95) u125 125)⟩⟩,⟨⟨Z638,Z4438,Z638,Z638⟩,⟨(R u76 Z1430 76),Z5417,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2342 u125 125),(R Z6860 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3472,Z7613,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z790 76),Z4647,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u1 Z1668 1),(R Z5557 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u114 Z2602 114),(R Z6995 u28 28),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4086 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1046 u53 53),Z5049,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5794 u107 107),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u57 Z2945 57),Z7199,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4310,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1248 57),Z5319,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z6761 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,Z7389,Z3325,Z3325⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4483,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1496 u95 95) u125 125),Z5449,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2402,Z6888,Z2402,Z2402⟩,⟨Z3546,Z7713,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z821 1),(R Z4722 u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1735 u38 38) u50 50),Z5596,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2635,Z7045,Z2635,Z2635⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z899 114),Z4956,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1779,(R Z5663 u107 107),Z1779,Z1779⟩,⟨Z2674,Z7090,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z319 71),Z4203,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,Z5220,Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z5846,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),(R Z7254 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4363,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1337 u122 122),Z5358,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2210 u44 44),(R (R Z6796 u28 28) u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3384,Z7463,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),(R Z4577 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u31 Z1560 31),Z5487,(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨Z2443,Z6914,Z2443,Z2443⟩,⟨Z3611,Z7803,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,Z4992,Z943,Z943⟩,⟨Z1824,Z5686,Z1824,Z1824⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z7130 u28 28),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4247,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z5250,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z6726 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3203 126),Z7295,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z609,Z4415,Z609,Z609⟩,⟨(R Z1390 u95 95),(R Z5394 u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2310,(R Z6836 u68 68),Z2310,Z2310⟩,⟨Z3443,Z7587,Z3443,Z3443⟩⟩,⟨⟨(R Z754 u95 95),(R Z4615 u107 107),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1646,(R Z5529 u120 120),Z1646,Z1646⟩,⟨(R u108 Z2487 108),(R Z6961 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3967,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z5026 u107 107) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 Z1852 108),Z5769,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u54 Z2881 54),Z7165,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u65 Z430 65),Z4283,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1207 u8 8) u20 20),Z5285,(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨(R Z2081 u120 120),(R Z6746 u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3293 126),Z7350,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z647,Z4450,Z647,Z647⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5423,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2347 u125 125),(R Z6867 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3491,Z7624,Z3491,Z3491⟩⟩,⟨⟨(R u76 Z797 76),(R Z4662 u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1675 1),(R Z5569 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z7020,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3715⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4094,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1054,Z5193,Z1054,Z1054⟩,⟨(R u102 Z1954 102),(R Z5800 u107 107),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2956 121),Z7210,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z473,Z4318,Z473,Z473⟩,⟨(R u121 Z1270 121),Z5326,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6771 u68 68),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3335,Z7406,Z3335,Z3335⟩⟩,⟨⟨Z684,Z4495,Z684,Z684⟩,⟨(R u126 Z1530 126),(R Z5464 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2406,Z6893,Z2406,Z2406⟩,⟨Z3563,Z7725,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z840 65),Z4731,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u114 (R u102 Z1744 102) 114),Z5610,(R u114 (R u102 Z1744 102) 114),(R u114 (R u102 Z1744 102) 114)⟩,⟨Z2645,Z7054,Z2645,Z2645⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z4929,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u114 Z1754 114),(R Z5617 u107 107),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2657,Z7065,Z2657,Z2657⟩⟩,⟨⟨(R u102 Z291 102),(R Z4111 u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u117 Z1067 117),(R Z5199 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z1963 102),(R (R Z5814 u107 107) u120 120),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z3019 57),Z7224,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4334 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1279 121),(R Z5337 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2164 108),(R Z6779 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3352,Z7418,Z3352,Z3352⟩⟩,⟨⟨Z692,Z4506,Z692,Z692⟩,⟨(R u126 Z1541 126),Z5471,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2412,Z6899,Z2412,Z2412⟩,⟨Z3572,(R Z7748 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 (R u84 Z905 84) 114),Z4964,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1791,Z5671,Z1791,Z1791⟩,⟨(R u114 (R u84 Z2696 84) 114),Z7100,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨(R u71 Z325 71),Z4215,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1116,Z5228,Z1116,Z1116⟩,⟨(R u7 Z1995 7),(R Z5872 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3069 u107 107),Z7270,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z545 u107 107),Z4375,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u31 Z1352 31),Z5375,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6812 u68 68),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3412,Z7481,Z3412,Z3412⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4586,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u31 Z1568 31),(R Z5506 u120 120),(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R Z2452 u107 107),(R Z6922 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3620,Z7825,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3911,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),Z5000,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1834,(R Z5706 u120 120),Z1834,Z1834⟩,⟨(R Z2848 u53 53),Z7147,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z387,Z4259,Z387,Z387⟩,⟨(R u71 Z1158 71),Z5257,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2038,(R Z6732 u68 68),Z2038,Z2038⟩,⟨(R (R Z3232 u61 61) u64 64),Z7325,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z625,Z4424,Z625,Z625⟩,⟨(R u84 Z1422 84),Z5401,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2321 u61 61),(R (R Z6843 u28 28) u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3452,(R Z7594 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z4630,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R Z1655 u95 95),Z5544,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u108 Z2497 108),Z6968,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3666⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4063,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1018 84),Z5034,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨(R u54 Z2890 54),Z7181,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z450,(R Z4301 u120 120),Z450,Z450⟩,⟨(R u84 Z1225 84),Z5293,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2097 57),(R Z6751 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3315 u120 120),(R Z7359 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z653,Z4463,Z653,Z653⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5433,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u126 Z2386 126),(R Z6876 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3503,(R Z7649 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z803 76),Z4671,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1700 65),Z5586,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2619,Z7034,Z2619,Z2619⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3821,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z881,Z4936,Z881,Z881⟩,⟨(R u114 Z1758 114),(R Z5624 u107 107),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R Z2661 u113 113),Z7075,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u7 Z308 7),Z4119,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,Z5206,Z1079,Z1079⟩,⟨(R (R u102 Z1973 102) u118 118),Z5822,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u57 Z3029 57),Z7241,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z485,Z4342,Z485,Z485⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5343 u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2187 u122 122),(R Z6785 u68 68),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3359,Z7441,Z3359,Z3359⟩⟩,⟨⟨Z699,(R Z4555 u107 107),Z699,Z699⟩,⟨(R u126 Z1546 126),(R (R Z5478 u107 107) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2426,Z6904,Z2426,Z2426⟩,⟨Z3591,(R Z7753 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3862,Z35,Z35⟩,⟨(R u114 Z910 114),Z4977,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R Z1815 u107 107),(R (R Z5677 u107 107) u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u114 Z2706 114),Z7111,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u71 Z329 71),Z4224,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1127 u118 118),Z5237,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2010 71),(R Z6716 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7276,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4387 u107 107),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1361,(R Z5382 u107 107),Z1361,Z1361⟩,⟨(R u108 Z2285 108),(R Z6822 u68 68),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3422,(R Z7524 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4594 u107 107),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u31 Z1577 31),(R Z5512 u107 107),(R u31 Z1577 31),(R u31 Z1577 31)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6932,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3642,Z7846,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3927,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,Z5014,Z969,Z969⟩,⟨(R Z1843 u44 44),(R (R Z5758 u107 107) u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u117 Z2863 117),Z7153,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4267,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1171 71),Z5272,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2054 u8 8) u38 38),(R Z6737 u68 68),(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨Z3254,(R Z7333 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z632,(R Z4434 u107 107),Z632,Z632⟩,⟨Z1427,Z5411,Z1427,Z1427⟩,⟨Z2334,(R Z6856 u68 68),Z2334,Z2334⟩,⟨Z3469,Z7607,Z3469,Z3469⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z4642,(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1659,Z5550,Z1659,Z1659⟩,⟨Z2504,Z6985,Z2504,Z2504⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4075,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 (R Z1022 u68 68) 84),Z5040,(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5789 u107 107),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u57 Z2939 57),Z7194,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z460,Z4306,Z460,Z460⟩,⟨(R u57 Z1242 57),Z5312,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),(R Z6757 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,Z7377,Z3321,Z3321⟩⟩,⟨⟨(R Z674 u46 46),(R Z4478 u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1481,(R Z5445 u107 107),Z1481,Z1481⟩,⟨(R u126 Z2393 126),Z6885,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3521,(R Z7691 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z814 1),Z4704,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1714,Z5591,Z1714,Z1714⟩,⟨Z2629,Z7040,Z2629,Z2629⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z892 84),Z4950,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1770,Z5630,Z1770,Z1770⟩,⟨Z2666,Z7082,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z316 7),Z4195,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u54 Z1089 54),Z5212,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1977,(R Z5836 u120 120),Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R Z7250 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z512,(R Z4358 u120 120),Z512,Z512⟩,⟨Z1320,Z5350,Z1320,Z1320⟩,⟨Z2207,(R Z6790 u68 68),Z2207,Z2207⟩,⟨Z3376,(R Z7448 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z703,Z4564,Z703,Z703⟩,⟨(R u31 Z1557 31),Z5483,(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨Z2435,Z6910,Z2435,Z2435⟩,⟨Z3606,(R Z7766 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z4983,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1819,Z5682,Z1819,Z1819⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z7121,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4243 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),Z5246,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R (R Z6721 u28 28) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u108 Z3117 108),Z7292,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4403,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1376,(R Z5389 u107 107),Z1376,Z1376⟩,⟨(R u108 (R Z2289 u107 107) 108),(R Z6832 u68 68),(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨Z3428,(R Z7578 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4610 u107 107) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u31 Z1614 31),(R Z5523 u107 107),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2482,Z6941,Z2482,Z2482⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3947,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),Z5020,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1847,(R Z5765 u120 120),Z1847,Z1847⟩,⟨Z2869,Z7160,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z424 65),(R Z4278 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1197,(R Z5277 u107 107),Z1197,Z1197⟩,⟨(R u102 Z2067 102),(R Z6742 u68 68),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R Z3261 u95 95) u125 125),Z7340,(R (R Z3261 u95 95) u125 125),(R (R Z3261 u95 95) u125 125)⟩⟩,⟨⟨Z641,Z4439,Z641,Z641⟩,⟨(R u84 Z1431 84),Z5419,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2344 u125 125),(R Z6861 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3475,Z7615,Z3475,Z3475⟩⟩,⟨⟨(R u76 Z791 76),Z4648,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u1 Z1669 1),(R Z5558 u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z6998 u28 28),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4087 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u53 53),(R Z5054 u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1911 117),(R Z5795 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2946 57),Z7200,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z469 76),Z4311,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1250 57),Z5320,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),(R Z6762 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z7390,Z3326,Z3326⟩⟩,⟨⟨Z679,Z4486,Z679,Z679⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5451 u120 120),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2403,Z6889,Z2403,Z2403⟩,⟨Z3547,Z7716,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z823 1),(R Z4723 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1739 102),Z5597,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2637,Z7046,Z2637,Z2637⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z901 84),Z4958,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1782,Z5664,Z1782,Z1782⟩,⟨Z2683,Z7092,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z320 71),Z4206,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1107,Z5221,Z1107,Z1107⟩,⟨(R u7 Z1987 7),(R Z5851 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),(R Z7255 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z519,Z4366,Z519,Z519⟩,⟨(R Z1338 u122 122),(R Z5360 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2212 u44 44),(R Z6807 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3385,Z7465,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),(R Z4578 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u31 Z1562 31),Z5489,(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨(R Z2448 u107 107),Z6915,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3613,Z7806,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z944 84),(R Z4993 u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1825,(R Z5690 u120 120),Z1825,Z1825⟩,⟨Z2825,(R Z7132 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),Z4251,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5251,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u71 Z2023 71),(R Z6728 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3209 126),(R Z7297 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z615,Z4418,Z615,Z615⟩,⟨Z1391,Z5395,Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6837 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,(R Z7589 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z758,(R Z4618 u107 107),Z758,Z758⟩,⟨Z1650,Z5530,Z1650,Z1650⟩,⟨Z2488,Z6963,Z2488,Z2488⟩,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4055,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1009 84),(R Z5027 u107 107),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u108 Z1855 108),(R Z5771 u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u54 Z2882 54),Z7170,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u65 Z431 65),Z4286,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),Z5287,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2083,(R Z6747 u68 68),Z2083,Z2083⟩,⟨(R u126 Z3294 126),(R Z7354 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z649,Z4451,Z649,Z649⟩,⟨(R u76 Z1436 76),(R Z5428 u120 120),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2377 126),(R Z6869 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3495,Z7625,Z3495,Z3495⟩⟩,⟨⟨Z799,(R Z4663 u120 120),Z799,Z799⟩,⟨(R u65 Z1689 65),Z5570,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7021,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4095,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u117 Z1056 117),Z5194,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1955 102),(R Z5801 u107 107),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2957 121),(R Z7217 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4319,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1271 121),Z5328,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6772 u68 68),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3337,Z7412,Z3337,Z3337⟩⟩,⟨⟨Z685,(R Z4501 u120 120),Z685,Z685⟩,⟨(R u126 Z1533 126),Z5465,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2407,Z6894,Z2407,Z2407⟩,⟨Z3564,(R Z7741 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z843 65),Z4922,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u114 Z1746 114),Z5612,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2646,Z7055,Z2646,Z2646⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34039 ok34039)
