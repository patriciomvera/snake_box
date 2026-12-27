import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s31078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 7453277329477995986980) (lf 57349)) (node (lf 12013854883) (lf 1026938371845161046) (lf 12013854883) (lf 12013854883)) (node (lf 1712265) (lf 9371981916323250487348) (lf 1712265) (lf 1712265)) (node (lf 197920146923622) (lf 1103503967650562116) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 1155211) (lf 1008892087498440732) (lf 999903583229689918) (lf 1155211)) (node (lf 26941055082509) (lf 8486276978811053899804) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432081) (lf 963882476215304250) (lf 14027432081) (lf 14027432081)) (node (lf 8121147495) (lf 8191264170624869285896) (lf 8121147495) (lf 8121147495))) (node (node (lf 936845489248239752) (lf 1026919680415924276) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 29140480991253) (lf 9371954881531346681884) (lf 29140480991253) (lf 29140480991253)) (node (lf 2040033) (lf 8412670172889455689804) (lf 2040033) (lf 2040033)) (node (lf 3449251) (lf 7674737324360576057356) (lf 3449251) (lf 3449251))) (node (node (lf 981871590655615114) (lf 139647037456442) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 175926223028272) (lf 9371927868729675431980) (lf 175926223028272) (lf 175926223028272)) (node (lf 9371954918371161129118) (lf 9371972933313251541088) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3506485) (lf 7674593214670058078230) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597573) (lf 3506547) (lf 7453277330577507614758) (lf 1597573)) (node (lf 125906229436579) (lf 1035947767908483083) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336231399437) (lf 1035933474257109046) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648378493358686254) (lf 7305577260705321746440) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 112711552835717) (lf 94561624227851) (lf 130854232637544) (lf 112711552835717)) (node (lf 846771849111306380) (lf 918820090991263772) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698602707) (lf 1026940568519524410) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 8191020978444014092300) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 112155286749191) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 864785690750533676) (lf 30239992635415) (lf 30239992635415)) (node (lf 999920078253867210) (lf 9150611993433217990732) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 7305586274501646270484) (lf 3162383) (lf 3162383))) (node (node (lf 990878240020267148) (lf 1026926277217255488) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 1026919677798301748) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 1103486371437723656) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 101165136936982) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 7010555475006696325162) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1117015860944044043) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 1144030862041055286) (lf 1695823) (lf 1695823)) (node (lf 17248936145) (lf 8781325793804024987656) (lf 17248936145) (lf 17248936145))) (node (node (lf 1187979) (lf 1026915279751708679) (lf 8191291228506517274698) (lf 1187979)) (node (lf 16040468655) (lf 1116978477548388380) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 9150503900445091135552) (lf 1761367) (lf 1761367)) (node (lf 69826438225983) (lf 7305604284502109274124) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954862087519248530) (lf 126450682740747) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1414164371814629402) (lf 7527136367765052981292) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 9150593983432754987092) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375389) (lf 828753600833699860) (lf 3375389) (lf 3375389))) (node (node (lf 10671579287) (lf 981896874993221643) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 8486367063997741006900) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134550210374361710628) (lf 1103490770289606676) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3293515) (lf 8781587010278994346006) (lf 3293515) (lf 3293515)))) (node (node (node (lf 188423) (lf 85771235541020) (lf 8781559999676346351658) (lf 188423)) (node (lf 101166882259080) (lf 1144040758250029158) (lf 101166882259080) (lf 101166882259080)) (node (lf 14966972619) (lf 1035953265466703926) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 8191102041038283653128) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 954862086109429812) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 8265096193911231774748) (lf 12953460909) (lf 12953460909)) (node (lf 14430036119) (lf 8412697187890150195264) (lf 14430036119) (lf 14430036119)) (node (lf 17249067201) (lf 7305676342096147333132) (lf 17249067201) (lf 17249067201))) (node (node (lf 1543675913) (lf 117657073008698) (lf 1543675913) (lf 1543675913)) (node (lf 69823216705591) (lf 9371864818334892130348) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195735) (lf 9371972927815693402198) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162411) (lf 8781559987581718446100) (lf 3162411) (lf 3162411))) (node (node (lf 532497) (lf 1026937272333533268) (lf 532497) (lf 532497)) (node (lf 12027736546106338197510) (lf 8412679166894570913844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214755541699262988326) (lf 1103486374122078256) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359067) (lf 101165405372442) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548869) (lf 3309929) (lf 7453340379872779288612) (lf 548869)) (node (lf 8338730055520019054755) (lf 1117010364661170262) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175202411205714526218) (lf 116553870164022) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15235375275) (lf 5534653800828964536328) (lf 15235375275) (lf 15235375275))) (node (node (lf 1155085) (lf 1026906486276390940) (lf 107764488405060) (lf 1155085)) (node (lf 103915728511147) (lf 810733698726395932) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101206673) (lf 1035940071326974010) (lf 15101206673) (lf 15101206673)) (node (lf 8523800663) (lf 5534689831825006821388) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 1116991672695062580) (lf 1812127763) (lf 1812127763)) (node (lf 169328347742228) (lf 9150620974244193681436) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232909840411) (lf 8265105227498765598796) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 8191264172823892541452) (lf 3178761) (lf 3178761))) (node (node (lf 1946378261) (lf 918839882200645643) (lf 1946378261) (lf 1946378261)) (node (lf 1153027620231151800) (lf 9150611975841031946284) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510338129) (lf 9150621013826612281444) (lf 6510338129) (lf 6510338129)) (node (lf 3424567) (lf 7453250300183650320406) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3424633) (lf 909828290939273254) (lf 1204363)) (node (lf 12148056197) (lf 1144034161180262490) (lf 12148056197) (lf 12148056197)) (node (lf 114912724082885) (lf 963882476215304246) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958119) (lf 5682272789415183171592) (lf 1958119) (lf 1958119))) (node (node (lf 7527046280383705464964) (lf 864785695515344940) (lf 891817186803892286) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 1026906483658768412) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 1117015860944044090) (lf 14698569875) (lf 14698569875)) (node (lf 25233924200) (lf 6051207673089068548108) (lf 25233924200) (lf 25233924200))) (node (node (lf 5704425477) (lf 116557292929078) (lf 5704425477) (lf 5704425477)) (node (lf 11437512784544503578662) (lf 1008900880973873196) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999919527894007962) (lf 9372062994310682837068) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 675621314945531924) (lf 3293455) (lf 3293455))) (node (node (lf 990895282651824268) (lf 1035933474257109003) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14161633475) (lf 918833285130829876) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 1103496267042521096) (lf 1892579) (lf 1892579)) (node (lf 3522881) (lf 855766399552307222) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 116557292929035) (lf 936849888971980842) (lf 4630814725)) (node (lf 11208532105) (lf 1144037459983581280) (lf 11208532105) (lf 11208532105)) (node (lf 7449747535) (lf 1035945568885194806) (lf 7449747535) (lf 7449747535)) (node (lf 17181819088) (lf 7010456377123196321800) (lf 17181819088) (lf 17181819088))) (node (node (lf 1695889) (lf 1116987273641295883) (lf 999913473465630800) (lf 1695889)) (node (lf 12819226791) (lf 8043645193033766928412) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 8265096213702441074752) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304358887615) (lf 8781343810401557757964) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1237015) (lf 136348770959414) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 8265006130714777223212) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701911) (lf 9150621005030519259220) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178785) (lf 7453250299084138692628) (lf 3178785) (lf 3178785))) (node (node (lf 14966579351) (lf 1026932874555457612) (lf 14966579351) (lf 14966579351)) (node (lf 13758931077) (lf 7896125296833490157620) (lf 13758931077) (lf 13758931077)) (node (lf 134155788124324) (lf 1103472078725873686) (lf 134155788124324) (lf 134155788124324)) (node (lf 3244369) (lf 828753601236353050) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 864776894657298443) (lf 7453340386469849055280) (lf 1237127)) (node (lf 10994520702001000833034) (lf 1144050653250650123) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 16040845519) (lf 1144040757645852726) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 7453277314084833198088) (lf 2023635) (lf 2023635))) (node (node (lf 139273) (lf 963869282075574283) (lf 139273) (lf 139273)) (node (lf 11879686289) (lf 8043744272225569259548) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068439) (lf 8486511185782886891584) (lf 135804653068439) (lf 135804653068439)) (node (lf 2105569) (lf 8781415867995595816972) (lf 2105569) (lf 2105569))) (node (node (lf 1269787) (lf 123151745236999) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608856825886) (lf 8412670155297269645356) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202833862863) (lf 8412724223781565628506) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309867) (lf 7305604289999667413014) (lf 3309867) (lf 3309867))) (node (node (lf 10625756967207314882576) (lf 1035944469373550603) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 15503843527) (lf 8412697181293080428596) (lf 15503843527) (lf 15503843527)) (node (lf 135805726941383) (lf 1103503966308384816) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539291) (lf 7453376403172240179226) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286739) (lf 3260783) (lf 891802893152731172) (lf 286739)) (node (lf 55528894341157) (lf 1008926169741606919) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 126450682773558) (lf 13758980291) (lf 13758980291)) (node (lf 15168258218) (lf 7453115184498247565320) (lf 15168258218) (lf 15168258218))) (node (node (lf 81000833945388945089052676) (lf 1116978478555529244) (lf 108864000032838) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 8043591149838238384156) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107619411) (lf 1026937269984591930) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 6272559594774731063308) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1144013269854748683) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 7527082324569524437036) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558295504352788506) (lf 8265123241897275113548) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 1071933684510949388) (lf 3293449) (lf 3293449))) (node (node (lf 1279038238836817932) (lf 963875882433953856) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 9372062976718496792620) (lf 4765294659) (lf 4765294659)) (node (lf 15101321425) (lf 1103458883646619656) (lf 15101321425) (lf 15101321425)) (node (lf 3391803) (lf 7453277321781414592534) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3539321) (lf 1071957877524906022) (lf 1597587)) (node (lf 125906229436549) (lf 1026943869403299936) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713566560397) (lf 1035940071326974006) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 828744803935240200) (lf 17114718439) (lf 17114718439))) (node (node (lf 253969) (lf 918828891312324652) (lf 936853183077679166) (lf 253969)) (node (lf 4228243499) (lf 864776894657544220) (lf 4228243499) (lf 4228243499)) (node (lf 186922681647124) (lf 1117019159478976570) (lf 186922681647124) (lf 186922681647124)) (node (lf 2105589) (lf 7453160222693544607756) (lf 2105589) (lf 2105589))) (node (node (lf 117108525670547) (lf 119852807667723) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526453) (lf 864785690750566444) (lf 12953526453) (lf 12953526453)) (node (lf 14832853149) (lf 9150548947436481200212) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 6493947549655459119124) (lf 3277079) (lf 3277079))) (node (node (lf 516127) (lf 1116998270033264704) (lf 516127) (lf 516127)) (node (lf 55531042086981) (lf 1035926877187293236) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139264549) (lf 1103464381473275916) (lf 57731139264549) (lf 57731139264549)) (node (lf 3162439) (lf 7674737329858134196246) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 136348502523915) (lf 7453367404769078444074) (lf 11074117765)) (node (lf 12416589989) (lf 1117018059967332363) (lf 12416589989) (lf 12416589989)) (node (lf 6375989319) (lf 1026940568519524406) (lf 6375989319) (lf 6375989319)) (node (lf 17181573296) (lf 8191047997842755108872) (lf 17181573296) (lf 17181573296))) (node (node (lf 1302663) (lf 98965375074356) (lf 1302663) (lf 1302663)) (node (lf 35737416622125) (lf 9371810766343270563868) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856248573974) (lf 9371900858127027437632) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153061708850118878) (lf 828753600296828940) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 47832447049751) (lf 105562176487482) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 9371810775139363586092) (lf 12684992669) (lf 12684992669)) (node (lf 52232909938767) (lf 8486484176279750525014) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195173) (lf 101165002719252) (lf 3195173) (lf 3195173))) (node (node (lf 532511) (lf 1117004867103031372) (lf 532511) (lf 532511)) (node (lf 125908377247941) (lf 8486421107193269551156) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616135) (lf 1103496267982045206) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391829) (lf 7453250302382673575962) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1188959098322862084) (lf 954848888546885643) (lf 8781541988576371720240) (lf 1188959098322862084)) (node (lf 783720904639398026) (lf 774704901707366428) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1513262256791076880) (lf 963875879145439290) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1728691) (lf 101164197412872) (lf 1728691) (lf 1728691))) (node (node (lf 663569) (lf 981883684142137396) (lf 663569) (lf 663569)) (node (lf 1466419) (lf 9150548916650155622428) (lf 1466419) (lf 1466419)) (node (lf 1761493) (lf 9150611986836148224064) (lf 1761493) (lf 1761493)) (node (lf 3187075) (lf 891813890684928012) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897477251082) (lf 125351036928011) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935485086) (lf 8412679162496524402732) (lf 105565935485086) (lf 105565935485086)) (node (lf 122610245099679) (lf 8486529214475047567450) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211569) (lf 7305649325995941199894) (lf 3211569) (lf 3211569))) (node (node (lf 3422871587) (lf 1144030862645379156) (lf 3422871587) (lf 3422871587)) (node (lf 1630405) (lf 8412724202890844700724) (lf 1630405) (lf 1630405)) (node (lf 1108016365720846534) (lf 134704134553680) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3318163) (lf 909811794104107034) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 828755801064947750) (lf 1106053)) (node (lf 10773348923200854310916) (lf 1026940568519524359) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8043708269824413548682) (lf 963875879145439286) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 630829) (lf 6124985639985762959368) (lf 630829) (lf 630829))) (node (node (lf 112710479126669) (lf 1144000075715018763) (lf 111063023288394) (lf 112710479126669)) (node (lf 103915460010125) (lf 9150395794262824747036) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586579) (lf 1026938369496236090) (lf 6107586579) (lf 6107586579)) (node (lf 17114783975) (lf 7231790286609372577804) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161207443) (lf 9328607286) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 8412526040109193527340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245066955) (lf 8412724216084984234060) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 6272568606372032331796) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230797) (lf 981890277923356683) (lf 121506572230797) (lf 121506572230797)) (node (lf 5570617411) (lf 954862082686631988) (lf 5570617411) (lf 5570617411)) (node (lf 1153045214564942032) (lf 1103472077786349576) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211583) (lf 891813891356016662) (lf 3211583) (lf 3211583)))) (node (node (node (lf 872488965) (lf 3359103) (lf 7674737338654227218470) (lf 872488965)) (node (lf 56628540203047) (lf 1035951066443415563) (lf 56628540203047) (lf 56628540203047)) (node (lf 936861435992506508) (lf 1008922871206674486) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040911055) (lf 7453160220494521352200) (lf 16040911055) (lf 16040911055))) (node (node (lf 385035) (lf 981879286095626284) (lf 8191291226307494019142) (lf 385035)) (node (lf 7449600047) (lf 981870486714007580) (lf 7449600047) (lf 7449600047)) (node (lf 14295916693) (lf 7896125303430559924288) (lf 14295916693) (lf 14295916693)) (node (lf 2007229) (lf 6125012663782550487052) (lf 2007229) (lf 2007229))) (node (node (lf 117110136348821) (lf 125353386082358) (lf 117110136348821) (lf 117110136348821)) (node (lf 136352328261812) (lf 1008900880973905964) (lf 136352328261812) (lf 136352328261812)) (node (lf 14832804045) (lf 8486484175180238897236) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 7453178241490100633620) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 954875276826345483) (lf 6375596059) (lf 6375596059)) (node (lf 11953940565910645915652) (lf 7896071253637961613364) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 1103472078591655956) (lf 7047258181) (lf 7047258181)) (node (lf 3293511) (lf 7674755344256643710998) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 810733698323546123) (lf 8781541985277836836906) (lf 13221798021)) (node (lf 101166882275492) (lf 1144039659006836836) (lf 101166882275492) (lf 101166882275492)) (node (lf 14027448519) (lf 1026943867054456886) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 6272640657369000624136) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 864790093561856052) (lf 1695903) (lf 1695903)) (node (lf 1369129474381430800) (lf 8412634117704157593628) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14967038151) (lf 8486466149786613104704) (lf 14967038151) (lf 14967038151)) (node (lf 1148553160883421374) (lf 8191102043237306908684) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 963857191810515078) (lf 116553870163979) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 69823350956091) (lf 8265060173910305767468) (lf 69823350956091) (lf 69823350956091)) (node (lf 105784551419033653416149022) (lf 9150593984532266614870) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 7674737328758622568468) (lf 3227943) (lf 3227943))) (node (node (lf 794653) (lf 963886874261880843) (lf 794653) (lf 794653)) (node (lf 56630151012419) (lf 8412670159695316156468) (lf 56630151012419) (lf 56630151012419)) (node (lf 56631493189671) (lf 134702523793446) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359063) (lf 8781415875692177211418) (lf 3359063) (lf 3359063)))) (node (node (node (lf 106507) (lf 963856091493089308) (lf 8781560002974881234992) (lf 106507)) (node (lf 3288703019) (lf 7895981168451274506268) (lf 3288703019) (lf 3288703019)) (node (lf 15101206735) (lf 1035933474257109050) (lf 15101206735) (lf 15101206735)) (node (lf 2007253) (lf 7453367386077380771848) (lf 2007253) (lf 2007253))) (node (node (lf 14026940557) (lf 1008905281906409524) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 9150566931048665137180) (lf 12148170915) (lf 12148170915)) (node (lf 2040023) (lf 9372062987713613070400) (lf 2040023) (lf 2040023)) (node (lf 3260675) (lf 7453340366678639755276) (lf 3260675) (lf 3260675))) (node (node (lf 120407060603027) (lf 126453166161978) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019871287591070) (lf 8265123224305089069100) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202699579551) (lf 9371981937213971415130) (lf 140202699579551) (lf 140202699579551)) (node (lf 3375413) (lf 828753600967917590) (lf 3375413) (lf 3375413))) (node (node (lf 11476967587) (lf 981902375839809622) (lf 11476967587) (lf 11476967587)) (node (lf 1630345) (lf 8486529193584326639668) (lf 1630345) (lf 1630345)) (node (lf 1108016365720617126) (lf 1103492972131467326) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440993) (lf 7453232293481722200100) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3178857) (lf 891813892295540772) (lf 90117)) (node (lf 15235080355) (lf 1035945571099918422) (lf 15235080355) (lf 15235080355)) (node (lf 114362498449544) (lf 9372062981116543303732) (lf 114362498449544) (lf 114362498449544)) (node (lf 16040878283) (lf 1103492972668338246) (lf 16040878283) (lf 16040878283))) (node (node (lf 1269899) (lf 1008892084880637963) (lf 104465953521726) (lf 1269899)) (node (lf 3288703013) (lf 9150359765465805717532) (lf 3288703013) (lf 3288703013)) (node (lf 1843409) (lf 981896874993221690) (lf 1843409) (lf 1843409)) (node (lf 8121147479) (lf 909801898499457032) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 1035926879402246196) (lf 1204243) (lf 1204243)) (node (lf 169328347856932) (lf 8486529180390187106332) (lf 169328347856932) (lf 169328347856932)) (node (lf 136354475983060) (lf 8486457149184428113996) (lf 136354475983060) (lf 136354475983060)) (node (lf 3514795) (lf 8191246158425383026700) (lf 3514795) (lf 3514795))) (node (node (lf 981870491076804746) (lf 139646432919563) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691421881) (lf 8412724198492798189612) (lf 106115691421881) (lf 106115691421881)) (node (lf 9371954918370892693662) (lf 9150621011627589025888) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3522869) (lf 8191102048734865047574) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138823) (lf 3252619) (lf 855785095410728998) (lf 1138823)) (node (lf 12148121765) (lf 1117012563415990362) (lf 12148121765) (lf 12148121765)) (node (lf 5167996941) (lf 1116998268757737526) (lf 5167996941) (lf 5167996941)) (node (lf 1648386740299874350) (lf 7453151213295266594824) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 112711552966797) (lf 94567328563244) (lf 882809987549134910) (lf 112711552966797)) (node (lf 846773498580074636) (lf 963856087936057372) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430134467) (lf 1117012562409111610) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161192) (lf 666609717644263436) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5704425491) (lf 112159246352438) (lf 5704425491) (lf 5704425491)) (node (lf 34638307581975) (lf 918828887084285996) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867162) (lf 9371972922318135263308) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211535) (lf 7453160227091591118868) (lf 3211535) (lf 3211535))) (node (node (lf 990895282651873428) (lf 1026926274868150283) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13624729795) (lf 1035926877187260468) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 1103489669972656136) (lf 1876195) (lf 1876195)) (node (lf 3375425) (lf 7305766419586253045782) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 7453277332776530870314) (lf 2483134469)) (node (lf 15503581351) (lf 1117015862219309152) (lf 15503581351) (lf 15503581351)) (node (lf 5436465227) (lf 981902372551442486) (lf 5436465227) (lf 5436465227)) (node (lf 17248936113) (lf 6125012661583527231496) (lf 17248936113) (lf 17248936113))) (node (node (lf 1187975) (lf 1026915282369413164) (lf 936859780147445834) (lf 1187975)) (node (lf 11745452199) (lf 1144000075715264540) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470535) (lf 9371864829330008408128) (lf 52232641470535) (lf 52232641470535)) (node (lf 1720444884563640414) (lf 7453178237092054122508) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 954862087049461892) (lf 126453166161974) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814563866) (lf 7822284272944942678060) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034767) (lf 9371954912317672259668) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391773) (lf 7010510426915794632724) (lf 3391773) (lf 3391773))) (node (node (lf 12819095707) (lf 1008918473160097799) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 9150449850652492824628) (lf 125908377182403) (lf 125908377182403)) (node (lf 134155788370116) (lf 1103492969312894996) (lf 134155788370116) (lf 134155788370116)) (node (lf 3342667) (lf 999881587628425238) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 85765799510027) (lf 891813893100847152) (lf 319495)) (node (lf 1400875) (lf 1144040757645852683) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 1117018059967332406) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 7010528434717234380808) (lf 2007267) (lf 2007267))) (node (node (lf 139277) (lf 954862082686615563) (lf 139277) (lf 139277)) (node (lf 1450157) (lf 8412670146501176623132) (lf 1450157) (lf 1450157)) (node (lf 16577650839) (lf 9150566950839874437184) (lf 16577650839) (lf 16577650839)) (node (lf 2105593) (lf 7453250294686092181516) (lf 2105593) (lf 2105593))) (node (node (lf 188425) (lf 119855827861562) (lf 188425) (lf 188425)) (node (lf 69823216672815) (lf 7896161321232462676012) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862875) (lf 9150621006130030886998) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195179) (lf 8781587009179482718228) (lf 3195179) (lf 3195179))) (node (node (lf 794641) (lf 1026937269984591883) (lf 794641) (lf 794641)) (node (lf 12027736550504854511622) (lf 8486466143189543338036) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407143526599) (lf 1103489672657010736) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391835) (lf 7305766421785276301338) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3342697) (lf 855774096133701668) (lf 155659)) (node (lf 1351717) (lf 1144031962157006934) (lf 1351717) (lf 1351717)) (node (lf 12175256455500754599946) (lf 117653516009526) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973761226) (lf 5682227753418909384712) (lf 15973761226) (lf 15973761226))) (node (node (lf 24740957921293) (lf 1035913685262712860) (lf 909835988728627270) (lf 24740957921293)) (node (lf 97318390292621) (lf 7084360458003596869660) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1117004865827602490) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 5682263784414951669772) (lf 8523800631) (lf 8523800631))) (node (node (lf 5570256915) (lf 1116991671687872523) (lf 5570256915) (lf 5570256915)) (node (lf 103916265447603) (lf 9371981903129110954012) (lf 103916265447603) (lf 103916265447603)) (node (lf 1558297154224275530) (lf 8486466156383682871372) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 909804097522712588) (lf 3211529) (lf 3211529))) (node (node (lf 1946378253) (lf 954868683179196480) (lf 1946378253) (lf 1946378253)) (node (lf 1153027620231151792) (lf 9371972904725949218860) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 193520556818512) (lf 9371981942711529554020) (lf 193520556818512) (lf 193520556818512)) (node (lf 3473719) (lf 7674611229068567592982) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335435) (lf 3449251) (lf 936849888703545382) (lf 1335435)) (node (lf 15369412773) (lf 1144034160575987723) (lf 15369412773) (lf 15369412773)) (node (lf 121510062301387) (lf 981896874993221686) (lf 121510062301387) (lf 121510062301387)) (node (lf 2089199) (lf 6124994647185017716744) (lf 2089199) (lf 2089199))) (node (node (lf 7527046286980976582794) (lf 918828887084204039) (lf 7674755366246876266558) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 1035913683047727132) (lf 4228259887) (lf 4228259887)) (node (lf 8043744303020015894674) (lf 1144037459110920250) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17249018103) (lf 6272568601973985820684) (lf 17249018103) (lf 17249018103))) (node (node (lf 5704687637) (lf 117656804573238) (lf 5704687637) (lf 5704687637)) (node (lf 11437512784544503578646) (lf 1026915279751790636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 8043744303011894837332) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 6051225691885624573972) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 1035933476740448320) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 981883680853540916) (lf 15235375299) (lf 15235375299)) (node (lf 1859779) (lf 1103503963624030216) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 7453367393773962166294) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 117656804573195) (lf 7305766430581369323562) (lf 9463472261)) (node (lf 12416589991) (lf 1035953265466703883) (lf 12416589991) (lf 12416589991)) (node (lf 5302214727) (lf 1117010363385823286) (lf 5302214727) (lf 5302214727)) (node (lf 17181819056) (lf 7305604282303086018568) (lf 17181819056) (lf 17181819056))) (node (node (lf 1302667) (lf 1116987274916986924) (lf 1071978764487688286) (lf 1302667)) (node (lf 16040452263) (lf 8265006121918684200988) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672326) (lf 8412670166292385923136) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310388959) (lf 7010501415318493364236) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3691175955) (lf 139647037456438) (lf 3691175955) (lf 3691175955)) (node (lf 12953559197) (lf 8412580083304722071596) (lf 12953559197) (lf 12953559197)) (node (lf 53332690001951) (lf 9371981933915436531796) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211553) (lf 7453277320681902964756) (lf 3211553) (lf 3211553))) (node (node (lf 14966841503) (lf 1035940071326973963) (lf 14966841503) (lf 14966841503)) (node (lf 15369674949) (lf 8043699249423435006004) (lf 15369674949) (lf 15369674949)) (node (lf 1892455) (lf 1103475377260806166) (lf 1892455) (lf 1892455)) (node (lf 3260753) (lf 7010510430214329516058) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1368199) (lf 864776899690758172) (lf 855780693203468336) (lf 1368199)) (node (lf 10994520702000933650442) (lf 1144050654123114616) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1712209) (lf 1144050653250650166) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 855785093397463048) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 963869285632622644) (lf 3288473609) (lf 3288473609)) (node (lf 1581233) (lf 8265105201110486532124) (lf 1581233) (lf 1581233)) (node (lf 135804116066455) (lf 9150593972437638709312) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105537) (lf 7010555458514021908492) (lf 2105537) (lf 2105537))) (node (node (lf 50031738724379) (lf 123154362794042) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251527134608588390430) (lf 9150539918246993887276) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862815) (lf 8486511200076538052698) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326251) (lf 7453178242589612261398) (lf 3326251) (lf 3326251))) (node (node (lf 2617548835) (lf 1117009264881107028) (lf 2617548835) (lf 2617548835)) (node (lf 15503909063) (lf 8486484157588052852788) (lf 15503909063) (lf 15503909063)) (node (lf 135805726941351) (lf 134702926594110) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162463) (lf 7674737332057157451802) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 8781541981979301953572) (lf 548883)) (node (lf 55528357404677) (lf 1008926172358901850) (lf 55528357404677) (lf 55528357404677)) (node (lf 14698520779) (lf 136347495383094) (lf 14698520779) (lf 14698520779)) (node (lf 130857051963562) (lf 8190984947447971807240) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 81000834017446539126980612) (lf 1116978477548142603) (lf 1071965575314260038) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 8264952078723155656732) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839151171) (lf 1117009263874179130) (lf 5839151171) (lf 5839151171)) (node (lf 17114800375) (lf 6493920523659648335884) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161191059) (lf 1144013270727770164) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 7822230229749414133804) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765570287405265141786) (lf 8412697194487219961932) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326217) (lf 5682272796012252938260) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 963875879145439243) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 98959939256372) (lf 5033730115) (lf 5033730115)) (node (lf 17248821471) (lf 1103463281693196296) (lf 17248821471) (lf 17248821471)) (node (lf 3440955) (lf 7674638250666331865110) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3187075) (lf 7305766428382346068006) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1026943867054456843) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724033677) (lf 1117004865827602486) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718415) (lf 7010438362724686807048) (lf 17114718415) (lf 17114718415))) (node (node (lf 385041) (lf 954857688331354156) (lf 7674755370644922777670) (lf 385041)) (node (lf 7449468971) (lf 918820090991296540) (lf 7449468971) (lf 7449468971)) (node (lf 1531270608053633044) (lf 1144040757645852730) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105565) (lf 7674521151578461880332) (lf 2105565) (lf 2105565))) (node (node (lf 117110136283283) (lf 119856096297014) (lf 117110136283283) (lf 117110136283283)) (node (lf 136902151184565) (lf 918828887084318764) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305045) (lf 9371909876321398472788) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 828747003763834900) (lf 3293463) (lf 3293463))) (node (node (lf 778271) (lf 1144019867529101376) (lf 778271) (lf 778271)) (node (lf 46734412128261) (lf 1144013269854797876) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778806341) (lf 1103490769752735756) (lf 6778806341) (lf 6778806341)) (node (lf 3211591) (lf 8191246163922941165590) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 774704900767711243) (lf 7453376411968333201450) (lf 13221601413)) (node (lf 11879620745) (lf 1117018061242564708) (lf 11879620745) (lf 11879620745)) (node (lf 7449731143) (lf 1035947767908483126) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 7010501413119470108680) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 98965106671668) (lf 1433735) (lf 1433735)) (node (lf 35737416605713) (lf 7822338307344378200092) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511432038389123694614) (lf 8043744292016778559552) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153061708850118846) (lf 7010510422517748121612) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 84023517546408279781031942) (lf 105557411708939) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864795044384964764) (lf 7822338316140471222316) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 69825364451415) (lf 9150566962934502342742) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227941) (lf 7305766418486741418004) (lf 3227941) (lf 3227941))) (node (node (lf 794655) (lf 1144026464598868044) (lf 794655) (lf 794655)) (node (lf 117111747289221) (lf 9150503893848021368884) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 134700241584150) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424597) (lf 7674611231267590848538) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122437) (lf 954848892238331932) (lf 7674755358550294872112) (lf 1122437)) (node (lf 1417261) (lf 7084324429206577840156) (lf 1417261) (lf 1417261)) (node (lf 1513262256791060496) (lf 981890277923356730) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1108019663920054450) (lf 7453340364479616499720) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5436219409) (lf 1008905279020367879) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 8265123215508996046876) (lf 3691421747) (lf 3691421747)) (node (lf 16711868629) (lf 9371972915721065496640) (lf 16711868629) (lf 16711868629)) (node (lf 3195139) (lf 909828289194442764) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 125353654517818) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139650863194286) (lf 8486466138791496826924) (lf 139650863194286) (lf 139650863194286)) (node (lf 140202699612367) (lf 9150612001129799385178) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244337) (lf 7453223278585886048278) (lf 3244337) (lf 3244337))) (node (node (lf 6644097059) (lf 1144030862041055243) (lf 6644097059) (lf 6644097059)) (node (lf 13356277897) (lf 8486511179185817124916) (lf 13356277897) (lf 13356277897)) (node (lf 1108016365720846502) (lf 16443179112) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342687) (lf 8781559990880253329434) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 7010528451209908797478) (lf 1138821)) (node (lf 10773348927598900822020) (lf 1026940570868416602) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1679437) (lf 981890277923356726) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 6493920521460625080328) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 1144000076588236828) (lf 114361558171728) (lf 112711552868493)) (node (lf 846773498580123812) (lf 9371756723147742019612) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698586323) (lf 1035945568885194810) (lf 14698586323) (lf 14698586323)) (node (lf 17114783959) (lf 7305577262904345001996) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013756563) (lf 105562176487478) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 9150395803058917769260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066907) (lf 8486511192379956658252) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 6493929535256949604372) (lf 3260685) (lf 3260685))) (node (node (lf 103914386137229) (lf 1008911876090232839) (lf 103914386137229) (lf 103914386137229)) (node (lf 6644359235) (lf 963869282075590708) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 1103473177297993736) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 909828289865531414) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 7674755353052736733222) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 1035951068926492768) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 990906280989769868) (lf 1026937269984591926) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040911023) (lf 7674521149379438624776) (lf 16040911023) (lf 16040911023))) (node (node (lf 647179) (lf 1008900883591462956) (lf 8781587036667273412678) (lf 647179)) (node (lf 11879702699) (lf 1008892084880883740) (lf 11879702699) (lf 11879702699)) (node (lf 14832803989) (lf 8265060184905422045248) (lf 14832803989) (lf 14832803989)) (node (lf 1810621) (lf 6272586616372495335436) (lf 1810621) (lf 1810621))) (node (node (lf 117110136283269) (lf 125351036895243) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 1026915279751823404) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 9150566961834990714964) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 6272631656766815633428) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 963882479503720524) (lf 4228112407) (lf 4228112407)) (node (lf 13758931139) (lf 8043645206227906461748) (lf 13758931139) (lf 13758931139)) (node (lf 7047258149) (lf 1103473178103300116) (lf 7047258149) (lf 7047258149)) (node (lf 3342663) (lf 8191264178321450680342) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7231862348606289805445) (lf 810733704162213916) (lf 7674755355251759988778) (lf 7231862348606289805445)) (node (lf 96768164659336) (lf 1117019160485757030) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966989007) (lf 1035951066443415606) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 828753600028393480) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 864790088797028363) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 8486421093999130017820) (lf 11879702701) (lf 11879702701)) (node (lf 16577716439) (lf 9150548936441364922432) (lf 16577716439) (lf 16577716439)) (node (lf 17249067257) (lf 747674510937079820) (lf 17249067257) (lf 17249067257))) (node (node (lf 117657878806662) (lf 116557561364538) (lf 117657878806662) (lf 117657878806662)) (node (lf 35738356211743) (lf 8412634126500250615852) (lf 35738356211743) (lf 35738356211743)) (node (lf 105785658228184424664121374) (lf 9371954913417183887446) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260711) (lf 8781541973183208931348) (lf 3260711) (lf 3260711))) (node (node (lf 4362313745) (lf 981901276059746388) (lf 4362313745) (lf 4362313745)) (node (lf 56630687883331) (lf 9150539922645040398388) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808136231) (lf 1103486373450989606) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408215) (lf 7453277323980437848090) (lf 3408215) (lf 3408215)))) (node (node (node (lf 221195) (lf 981870489734168604) (lf 891817192172601406) (lf 221195)) (node (lf 24741897609229) (lf 8043555121041219354652) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206733) (lf 1116998268757737530) (lf 15101206733) (lf 15101206733)) (node (lf 2007221) (lf 7453376393276635529224) (lf 2007221) (lf 2007221))) (node (node (lf 11879456905) (lf 1026919677798285319) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 8412724189696705167388) (lf 12148170899) (lf 12148170899)) (node (lf 1843413) (lf 7896161338824648720460) (lf 1843413) (lf 1843413)) (node (lf 3293443) (lf 8191210129628363997196) (lf 3293443) (lf 3293443))) (node (node (lf 120407194820755) (lf 136348502523962) (lf 120407194820755) (lf 120407194820755)) (node (lf 139650795946142) (lf 8412697176895033917484) (lf 139650795946142) (lf 139650795946142)) (node (lf 9371954918371161194702) (lf 9372063002007264231514) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3391797) (lf 7010510428015306260502) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 1008923973335646294) (lf 12013838499) (lf 12013838499)) (node (lf 1712325) (lf 9150611980239078457396) (lf 1712325) (lf 1712325)) (node (lf 9076870067985174806694) (lf 1103503967247908926) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 7010528450110397169700) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 101166076461092) (lf 155653)) (node (lf 12013887651) (lf 1035945568885194763) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 105557411708982) (lf 1663051) (lf 1663051)) (node (lf 16040878251) (lf 1103496271203270726) (lf 16040878251) (lf 16040878251))) (node (node (lf 1400971) (lf 1008892087766876188) (lf 909834889216999492) (lf 1400971)) (node (lf 11068262641749675245580) (lf 9371720694350722990108) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15101206673) (lf 1008918473160097850) (lf 15101206673) (lf 15101206673)) (node (lf 8121147447) (lf 8781559980984648679432) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 1035926877187244043) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856916) (lf 9150611967044938924060) (lf 169328347856916) (lf 169328347856916)) (node (lf 1794139) (lf 9150539935839179931724) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 891789699013197836) (lf 3547567) (lf 3547567))) (node (node (lf 981871590588432522) (lf 139647305891898) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691389105) (lf 9150593961442522431532) (lf 106115691389105) (lf 106115691389105)) (node (lf 9371950412022486253726) (lf 9371981940512506298464) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3359031) (lf 747680008495218710) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 3375481) (lf 882806693175001126) (lf 1204359)) (node (lf 11611185285) (lf 1117012562409111563) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 1144019866924613686) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538181550126) (lf 8191020976244990836744) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 6346382602072256233604) (lf 94561892663307) (lf 7453376422963449479230) (lf 6346382602072256233604)) (node (lf 1433647) (lf 981870486713974812) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1026943867054456890) (lf 14430134419) (lf 14430134419)) (node (lf 206716307161192) (lf 8781316788803793485836) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3557007381) (lf 112155286749195) (lf 3557007381) (lf 3557007381)) (node (lf 65425170161687) (lf 954857684640120876) (lf 65425170161687) (lf 65425170161687)) (node (lf 999920078253801626) (lf 9150621000632472748108) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244303) (lf 7674521155976508391444) (lf 3244303) (lf 3244303))) (node (node (lf 990895282651873420) (lf 1026926277485690944) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14161600707) (lf 1144013269854765108) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 1103490769484300296) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 7453340372176197894166) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 85770966892555) (lf 891813892698193962) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1144037459715145824) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 1008923970718318646) (lf 5436465223) (lf 5436465223)) (node (lf 16040730801) (lf 6272586614173472079880) (lf 16040730801) (lf 16040730801))) (node (node (lf 1302673) (lf 1035922479140667403) (lf 8781587038866296668234) (lf 1302673)) (node (lf 12819226795) (lf 7822284264148849655836) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470487) (lf 7896161332227578953792) (lf 52232641470487) (lf 52232641470487)) (node (lf 1720444884563640382) (lf 8191048000041778364428) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7822230220957683957892) (lf 136348502523958) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414162721943142426) (lf 7896071249239915102252) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701915) (lf 9150611997831264501844) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440925) (lf 7453232284685629177876) (lf 3440925) (lf 3440925))) (node (node (lf 14966579355) (lf 1008918473160097803) (lf 14966579355) (lf 14966579355)) (node (lf 14295867589) (lf 9371810779537410097204) (lf 14295867589) (lf 14295867589)) (node (lf 134155788370084) (lf 134700107366420) (lf 134155788370084) (lf 134155788370084)) (node (lf 3178833) (lf 1071939182069088278) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 85771235573788) (lf 909828291610361904) (lf 581639)) (node (lf 90067113590792198824411146) (lf 1144040758518464614) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 1144039658134208566) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 7453250292487068925960) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 954862086377865268) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 8486457122796149047324) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976631495) (lf 9371927879724791709760) (lf 122609976631495) (lf 122609976631495)) (node (lf 17249018081) (lf 8191120057635816423436) (lf 17249018081) (lf 17249018081))) (node (node (lf 172041) (lf 119852807700491) (lf 172041) (lf 172041)) (node (lf 69823216672799) (lf 8043735273822407524396) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025195679) (lf 9371981935014948159574) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244331) (lf 828747003898052630) (lf 3244331) (lf 3244331))) (node (node (lf 794689) (lf 1026937272601968724) (lf 794689) (lf 794689)) (node (lf 98531217821735768159698950) (lf 9371909858729212428340) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526567) (lf 1103490772168654896) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440987) (lf 7453340374375221149722) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286731) (lf 3162479) (lf 7453376408669798318116) (lf 286731)) (node (lf 55528357404707) (lf 1144031961552699403) (lf 55528357404707) (lf 55528357404707)) (node (lf 120410416455883) (lf 123151745237046) (lf 120410416455883) (lf 120410416455883)) (node (lf 15973761194) (lf 7010393326728413020168) (lf 15973761194) (lf 15973761194))) (node (node (lf 42334217805837) (lf 1035913683047514123) (lf 936857586492899398) (lf 42334217805837)) (node (lf 103915460059301) (lf 7527082315773431414812) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839167571) (lf 1144026463994478650) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 6051198665889813790732) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 1116991672963498036) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 9372062967922403770396) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558297154224275482) (lf 9150548943038434689100) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 8781559983183671934988) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 954868679756480523) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620096901296) (lf 9150620983040286703660) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101321437) (lf 9372063007504822370404) (lf 15101321437) (lf 15101321437)) (node (lf 3522871) (lf 8191120063133374562326) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3473785) (lf 999900283486847014) (lf 1597579)) (node (lf 15369281669) (lf 1144034161448697946) (lf 15369281669) (lf 15369281669)) (node (lf 114912724082829) (lf 1008918473160097846) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958095) (lf 6272568599774962565128) (lf 1958095) (lf 1958095))) (node (node (lf 7527046286980775231620) (lf 918828891043889196) (lf 8191264200311683235902) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 1116978477548355612) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1117018059967332410) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 7010438364923710062604) (lf 16712130745) (lf 16712130745))) (node (node (lf 46732801187861) (lf 117657073008694) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512780695877238806) (lf 1116987273641377836) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853205) (lf 8265105231896812109908) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 6125012668180596998164) (lf 3211543) (lf 3211543))) (node (node (lf 253979) (lf 1116998269764829248) (lf 253979) (lf 253979)) (node (lf 8338874188302428700867) (lf 1008905279020417076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 134699302060040) (lf 1859747) (lf 1859747)) (node (lf 3227973) (lf 7674728322658879438870) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 123154362793995) (lf 7453340383171314171946) (lf 10000343173)) (node (lf 11879637129) (lf 1117018059967332359) (lf 11879637129) (lf 11879637129)) (node (lf 6375989323) (lf 1144031961552699446) (lf 6375989323) (lf 6375989323)) (node (lf 15973613744) (lf 7453178234893030866952) (lf 15973613744) (lf 15973613744))) (node (node (lf 1433739) (lf 98965106638900) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 8412580074508629049372) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672278) (lf 8486457142587358347328) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310388927) (lf 7453223273088327909388) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3691241495) (lf 139646432886795) (lf 3691241495) (lf 3691241495)) (node (lf 12685058221) (lf 8486367059599694495788) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701903) (lf 9372062998708729348180) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277089) (lf 855785094202769428) (lf 3277089) (lf 3277089))) (node (node (lf 999903581552459926) (lf 1117004866834595916) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14295801989) (lf 8265060178308352278580) (lf 14295801989) (lf 14295801989)) (node (lf 57731273482311) (lf 134702523662358) (lf 57731273482311) (lf 57731273482311)) (node (lf 3342673) (lf 7453232287984164061210) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 918820090991050763) (lf 7453376415266868084784) (lf 1630343)) (node (lf 11745468587) (lf 6641602571436743295004) (lf 11745468587) (lf 11745468587)) (node (lf 12396644407632502292496) (lf 918839882200645690) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859795) (lf 909828288926007304) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 981883683873701940) (lf 5435957257) (lf 5435957257)) (node (lf 1450129) (lf 8412679153700431380508) (lf 1450129) (lf 1450129)) (node (lf 9076798001593970114710) (lf 9371954901322555981888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248821441) (lf 7453277316283856453644) (lf 17248821441) (lf 17248821441))) (node (node (lf 85231410240267290920763402) (lf 123151745237003) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117039) (lf 9371900847131911159852) (lf 140200686117039) (lf 140200686117039)) (node (lf 122610245099727) (lf 9150593986731289870426) (lf 122610245099727) (lf 122610245099727)) (node (lf 3457325) (lf 8191048005539336503318) (lf 3457325) (lf 3457325))) (node (node (lf 2885984291) (lf 1117009263874179083) (lf 2885984291) (lf 2885984291)) (node (lf 8486466157489704943750) (lf 9150566944242804670516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 134703329247300) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211615) (lf 7674755346455666966554) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 7674755351953225105444) (lf 548899)) (node (lf 55528894275589) (lf 1008926169741606923) (lf 55528894275589) (lf 55528894275589)) (node (lf 14698537163) (lf 918839882200645686) (lf 14698537163) (lf 14698537163)) (node (lf 827469) (lf 5534689829625983565832) (lf 827469) (lf 827469))) (node (node (lf 81000834017453136398098442) (lf 1116978478823964700) (lf 936859785516154954) (lf 81000834017453136398098442)) (node (lf 97318390243469) (lf 8412526031313100505116) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 1144030862041055290) (lf 5839151123) (lf 5839151123)) (node (lf 16712130791) (lf 828743704692031500) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 9060171830) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 8043591158634331406380) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610379350219) (lf 9150566957436944203852) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 6051207677487115059220) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 963875882702389312) (lf 121506572230805) (lf 121506572230805)) (node (lf 6644342851) (lf 864790088797044788) (lf 6644342851) (lf 6644342851)) (node (lf 15101305041) (lf 1103464381204840456) (lf 15101305041) (lf 15101305041)) (node (lf 3506491) (lf 855785094336987158) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7453340380972290916390) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1026943869671735392) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 1144026463994478646) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718383) (lf 7231799291609604079624) (lf 17114718383) (lf 17114718383))) (node (node (lf 647185) (lf 963864884028997639) (lf 8191264204709729747014) (lf 647185)) (node (lf 4228243495) (lf 954848888547131420) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 1144050653250650170) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105533) (lf 675616916899020812) (lf 2105533) (lf 2105533))) (node (node (lf 99516339626117) (lf 123151745204231) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711622837) (lf 954857684640153644) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 8265123246295321624660) (lf 15101305037) (lf 15101305037)) (node (lf 3408153) (lf 7010456383720266088468) (lf 3408153) (lf 3408153))) (node (node (lf 2080595991) (lf 1144019866924613643) (lf 2080595991) (lf 2080595991)) (node (lf 11953868503918561476612) (lf 7527136372163099492404) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6778806309) (lf 1103492968776024076) (lf 6778806309) (lf 6778806309)) (node (lf 3227975) (lf 891795196571336726) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 774704907143184412) (lf 7674737340853250474026) (lf 11074183301)) (node (lf 12416491657) (lf 1144039658738401380) (lf 12416491657) (lf 12416491657)) (node (lf 7449862223) (lf 1117012562409111606) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 7453223270889304653832) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 98959939239947) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 8043699236229295472668) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134471) (lf 8265105220901695832128) (lf 14430134471) (lf 14430134471)) (node (lf 1153061708849987774) (lf 7305658327697637818380) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 118208171532435) (lf 105562444922938) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 7896125292435443646508) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 8412724221582542372950) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162407) (lf 7453340371076686266388) (lf 3162407) (lf 3162407))) (node (node (lf 237585) (lf 1144026463994478603) (lf 237585) (lf 237585)) (node (lf 125907840311429) (lf 9371864822732938641460) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273252903) (lf 134702523777060) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 8191120065332397817882) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1187977) (lf 963856091224653852) (lf 8191264192615101841456) (lf 1187977)) (node (lf 26941055131685) (lf 7527046286976412385308) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448525) (lf 1008911876090232890) (lf 14027448525) (lf 14027448525)) (node (lf 2040053) (lf 8191210127429340741640) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 1008905281637974068) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 8412697168098940895260) (lf 3959857203) (lf 3959857203)) (node (lf 1843415) (lf 9150620994035402981440) (lf 1843415) (lf 1843415)) (node (lf 3227907) (lf 7231979437793722482700) (lf 3227907) (lf 3227907))) (node (node (lf 87421711769747) (lf 126452897726522) (lf 87421711769747) (lf 87421711769747)) (node (lf 139650863194270) (lf 9150548925446248644652) (lf 139650863194270) (lf 139650863194270)) (node (lf 140202699612319) (lf 9371972930014716657754) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260721) (lf 7674584207470803320854) (lf 3260721) (lf 3260721))) (node (node (lf 6644129827) (lf 981902375571374166) (lf 6644129827) (lf 6644129827)) (node (lf 1712327) (lf 9150593965840568942644) (lf 1712327) (lf 1712327)) (node (lf 1071983720075411622) (lf 1103489673596534846) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375457) (lf 828753601907441700) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 7453250308979743342630) (lf 1204357)) (node (lf 12148056227) (lf 1026940568519524363) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921925) (lf 1008911876090232886) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291535) (lf 828743704423596040) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95118293049477) (lf 810742494416699403) (lf 1071971072872398928) (lf 95118293049477)) (node (lf 792728653582860428) (lf 85765799723036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 1144031961552699450) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 7453151215494289850380) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 105557411676171) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 9371756731943835041836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245001371) (lf 9150593979034708475980) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 828744804740546580) (lf 3293453) (lf 3293453))) (node (node (lf 121506572181645) (lf 1008911878707740736) (lf 121506572181645) (lf 121506572181645)) (node (lf 13356277955) (lf 981883680853508148) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 1103478674856214536) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 936849887629803542) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 8191264187117543702566) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 1117015860944044039) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990904631520952460) (lf 1035944469373550646) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718415) (lf 8191029983444245594120) (lf 17114718415) (lf 17114718415))) (node (node (lf 647199) (lf 1008900880973791243) (lf 999907975907491910) (lf 647199)) (node (lf 11879702695) (lf 1026906483658801180) (lf 11879702695) (lf 11879702695)) (node (lf 14295802005) (lf 8412634137495366893632) (lf 14295802005) (lf 14295802005)) (node (lf 140753864720572) (lf 828747003226963980) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 810733704834072708) (lf 125353654517814) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 32439015923739) (lf 1116987273641410604) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832738461) (lf 8412724220483030745172) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 6493992585651732906004) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 963882479772155980) (lf 6375596055) (lf 6375596055)) (node (lf 14295802051) (lf 8265006135112823734324) (lf 14295802051) (lf 14295802051)) (node (lf 57731139018789) (lf 134702523645972) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195211) (lf 909809595080851478) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 85770967105564) (lf 8191264189316566958122) (lf 1105927)) (node (lf 101166211170440) (lf 1117019159478976523) (lf 101166211170440) (lf 101166211170440)) (node (lf 16040730831) (lf 1117015860944044086) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 7010510420318724866056) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 864790093830291508) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450159) (lf 9150503880653881835548) (lf 1450159) (lf 1450159)) (node (lf 14967038103) (lf 9371909865326282195008) (lf 14967038103) (lf 14967038103)) (node (lf 2105599) (lf 8781397853597086302220) (lf 2105599) (lf 2105599))) (node (node (lf 117658348609670) (lf 117656804573242) (lf 117658348609670) (lf 117658348609670)) (node (lf 69823350956087) (lf 8486421102795223040044) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424395685918) (lf 8486529212276024311894) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309863) (lf 7674755343157132083220) (lf 3309863) (lf 3309863))) (node (node (lf 6509797393) (lf 981901273039798283) (lf 6509797393) (lf 6509797393)) (node (lf 56630687948871) (lf 8043744285419708792884) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 1103490771766001706) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424599) (lf 909828290133966874) (lf 3424599) (lf 3424599)))) (node (node (node (lf 352267) (lf 981870486713761803) (lf 909831590682116158) (lf 352267)) (node (lf 3020251173) (lf 8264916049926136627228) (lf 3020251173) (lf 3020251173)) (node (lf 1712333) (lf 1144019866924613690) (lf 1712333) (lf 1712333)) (node (lf 2023543) (lf 8191246156226359771144) (lf 2023543) (lf 2023543))) (node (node (lf 14026940553) (lf 1026919680147488820) (lf 14026940553) (lf 14026940553)) (node (lf 98968060313746) (lf 8486511165991677591580) (lf 98968060313746) (lf 98968060313746)) (node (lf 16711950549) (lf 8043735291414593568844) (lf 16711950549) (lf 16711950549)) (node (lf 3318163) (lf 855760901994168332) (lf 3318163) (lf 3318163))) (node (node (lf 711654513434574986) (lf 136347495383051) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581121) (lf 8486484153190006341676) (lf 1581121) (lf 1581121)) (node (lf 8265145767599913156766) (lf 8486529217773582450784) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3424565) (lf 7305658333195195957270) (lf 3424565) (lf 3424565))) (node (node (lf 15235063971) (lf 1008923970718318603) (lf 15235063971) (lf 15235063971)) (node (lf 14027366537) (lf 9371972909123995729972) (lf 14027366537) (lf 14027366537)) (node (lf 66527500755045) (lf 134702925938750) (lf 66527500755045) (lf 66527500755045)) (node (lf 3514795) (lf 7453250307880231714852) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3228009) (lf 7305766427282834440228) (lf 286725)) (node (lf 15235113123) (lf 1117010364392734806) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 112155286782006) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040681643) (lf 5460866824533992112136) (lf 16040681643) (lf 16040681643))) (node (node (lf 1663115) (lf 1026906483658555403) (lf 936856486981271620) (lf 1663115)) (node (lf 97318390292645) (lf 810733698457960476) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712273) (lf 1026932871938015290) (lf 1712273) (lf 1712273)) (node (lf 8523800679) (lf 8781650052977196253192) (lf 8523800679) (lf 8523800679))) (node (node (lf 5570207763) (lf 1035926879670681652) (lf 5570207763) (lf 5570207763)) (node (lf 1387137825643986964) (lf 9371972895929856196636) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909905947) (lf 9371900864724097204300) (lf 52232909905947) (lf 52232909905947)) (node (lf 3383707) (lf 8781541968785162420236) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 918839886160166976) (lf 1286173) (lf 1286173)) (node (lf 141300197744825) (lf 9371954890327439704108) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 9372063005305799114848) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 7305676347593705472022) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3408249) (lf 891813892429758502) (lf 1335431)) (node (lf 15369347237) (lf 1117012563684425818) (lf 15369347237) (lf 15369347237)) (node (lf 5436448781) (lf 954875276826345526) (lf 5436448781) (lf 5436448781)) (node (lf 13503584176538181550126) (lf 666607518621007880) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7526974222789667537028) (lf 94567328596012) (lf 7674737351848366751806) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 1008892084880850972) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 1035951066443415610) (lf 14698569923) (lf 14698569923)) (node (lf 25233924214) (lf 5682272791614206427148) (lf 25233924214) (lf 25233924214))) (node (node (lf 5704491029) (lf 112159514787894) (lf 5704491029) (lf 5704491029)) (node (lf 11437260579116744491030) (lf 981879282806997036) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 990912328639266970) (lf 9371981929517390020684) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260687) (lf 8191029990041315360788) (lf 3260687) (lf 3260687))) (node (node (lf 8117414155484147122316) (lf 1035933476472012864) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235342531) (lf 864790088797077556) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 1103492968507588616) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 8191210135125922136086) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 98965106622475) (lf 909828291207708714) (lf 2483200005)) (node (lf 12416508069) (lf 1144037459110920203) (lf 12416508069) (lf 12416508069)) (node (lf 6376005711) (lf 1026938369496236086) (lf 6376005711) (lf 6376005711)) (node (lf 17248690353) (lf 6493947543058389352456) (lf 17248690353) (lf 17248690353))) (node (node (lf 1433745) (lf 1116987274648551468) (lf 8781650089261079969866) (lf 1433745)) (node (lf 16040452267) (lf 7896071240443822080028) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 8043735284817523802176) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884563509310) (lf 693631315408535564) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 954862087519248516) (lf 136347495350283) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953559221) (lf 8043645201829859950636) (lf 12953559221) (lf 12953559221)) (node (lf 53332690001999) (lf 9371972926716181774420) (lf 53332690001999) (lf 53332690001999)) (node (lf 3490077) (lf 6494019607249497178132) (lf 3490077) (lf 3490077))) (node (node (lf 12819095703) (lf 1026932871938015243) (lf 12819095703) (lf 12819095703)) (node (lf 15369609413) (lf 7822338320538517733428) (lf 15369609413) (lf 15369609413)) (node (lf 1099004218327990436) (lf 1103466581167652886) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211601) (lf 7453223280784909303834) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122439) (lf 864776899422322716) (lf 101166881767472) (lf 1122439)) (node (lf 10994466657705893576714) (lf 1144050653854679160) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714439) (lf 1117019159478976566) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 8191120055436793167880) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 963869285364187188) (lf 5435957261) (lf 5435957261)) (node (lf 12953460909) (lf 9150539909450900865052) (lf 12953460909) (lf 12953460909)) (node (lf 122609976533143) (lf 8412724209487914467392) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249018049) (lf 765688909446594572) (lf 17249018049) (lf 17249018049))) (node (node (lf 153933104447496) (lf 119856096297018) (lf 153933104447496) (lf 153933104447496)) (node (lf 96111964126363120197550110) (lf 8265096202707324796972) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202833862871) (lf 9372062999808240975958) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260715) (lf 7010456384819777716246) (lf 3260715) (lf 3260715))) (node (node (lf 6510092305) (lf 1035944471588290644) (lf 6510092305) (lf 6510092305)) (node (lf 15503777987) (lf 8265123228703135580212) (lf 15503777987) (lf 15503777987)) (node (lf 127008828350631) (lf 1103492971191943216) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490139) (lf 8191210137324945391642) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3244399) (lf 7674737337554715590692) (lf 548875)) (node (lf 55528894275619) (lf 1144031962425442390) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893214411) (lf 125351036928054) (lf 13893214411) (lf 13893214411)) (node (lf 15973564586) (lf 7305541231908302716936) (lf 15973564586) (lf 15973564586))) (node (node (lf 80999653353768227677749252) (lf 1035913685531148316) (lf 999907981276201030) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 7896017197248293535772) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 1008922871206674490) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 6124985642184786214924) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 1144013270459334708) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 7084360466799689891884) (lf 103915996995733) (lf 103915996995733)) (node (lf 1558297154224209946) (lf 9371909871923351961676) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260681) (lf 8781650055176219508748) (lf 3260681) (lf 3260681))) (node (node (lf 1946329101) (lf 954868683447631936) (lf 1946329101) (lf 1946329101)) (node (lf 1597507) (lf 9371981911925203976236) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 9372063008604333998182) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359035) (lf 7305703369191469744150) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3506553) (lf 101166210678822) (lf 1335443)) (node (lf 125906229502117) (lf 1026943867054456839) (lf 125906229502117) (lf 125906229502117)) (node (lf 121509793849541) (lf 1026932871938015286) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958063) (lf 6493929528659879837704) (lf 1958063) (lf 1958063))) (node (node (lf 139275) (lf 918828887084204043) (lf 909831585313407038) (lf 139275)) (node (lf 3154468903) (lf 1144000075715231772) (lf 3154468903) (lf 3154468903)) (node (lf 186922681647172) (lf 1144039658134208570) (lf 186922681647172) (lf 186922681647172)) (node (lf 1153058410315284664) (lf 7305586270103599759372) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516339626131) (lf 119855827861558) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512784544503480342) (lf 1144008871808253996) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832853197) (lf 8486466160781729382484) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 6272586620770541846548) (lf 3227927) (lf 3227927))) (node (node (lf 253975) (lf 1116998268757737483) (lf 253975) (lf 253975)) (node (lf 1613893) (lf 1026919677798334516) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1103463281961631756) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 7453376400973216923670) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 126452897726475) (lf 855777394668585002) (lf 10000375941)) (node (lf 12416508041) (lf 1117018060974129252) (lf 12416508041) (lf 12416508041)) (node (lf 7449731147) (lf 1008926169741606966) (lf 7449731147) (lf 7449731147)) (node (lf 140753461969072) (lf 7674539163777948139528) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1695883) (lf 98959670804491) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 9150449837458353291292) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 9150539929242110165056) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140203773386943) (lf 6272640659568023879692) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5838921751) (lf 139647305891894) (lf 5838921751) (lf 5838921751)) (node (lf 12685058205) (lf 9150449846254446313516) (lf 12685058205) (lf 12685058205)) (node (lf 69825498701855) (lf 8412697199984778100822) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178789) (lf 909828289731313684) (lf 3178789) (lf 3178789))) (node (node (lf 4362330141) (lf 1117004865827602443) (lf 4362330141) (lf 4362330141)) (node (lf 15369543813) (lf 8412634130898297126964) (lf 15369543813) (lf 15369543813)) (node (lf 57731273482279) (lf 1103490770423824406) (lf 57731273482279) (lf 57731273482279)) (node (lf 3375445) (lf 7305676349792728727578) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122313) (lf 954848891969896476) (lf 7674737344151785357360) (lf 1122313)) (node (lf 11611234467) (lf 774704901438930972) (lf 11611234467) (lf 11611234467)) (node (lf 1513254010252525584) (lf 954868679756480570) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1859763) (lf 999900281473581064) (lf 1859763) (lf 1859763))) (node (node (lf 401425) (lf 981883680853491723) (lf 401425) (lf 401425)) (node (lf 12953460881) (lf 8486466129995403804700) (lf 12953460881) (lf 12953460881)) (node (lf 15101255893) (lf 8486529200181396406336) (lf 15101255893) (lf 15101255893)) (node (lf 3162371) (lf 882806691430170636) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 123154631229498) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117023) (lf 8043744281021662281772) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699612375) (lf 9371954915616207143002) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178801) (lf 6125057705276382412822) (lf 3178801) (lf 3178801))) (node (node (lf 2886000675) (lf 1117009265149542484) (lf 2886000675) (lf 2886000675)) (node (lf 14027382981) (lf 9371927873127721943092) (lf 14027382981) (lf 14027382981)) (node (lf 135805189808295) (lf 134703463465030) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277151) (lf 8191264180520473935898) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 8191264186018032074788) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 1008926172627337306) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698504387) (lf 954868679756480566) (lf 14698504387) (lf 14698504387)) (node (lf 827437) (lf 5682263782215928414216) (lf 827437) (lf 827437))) (node (node (lf 95118293082253) (lf 1144000076319801372) (lf 999910180299456586) (lf 95118293082253)) (node (lf 103915728511117) (lf 8486313007608072929308) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107586627) (lf 1008923970718318650) (lf 6107586627) (lf 6107586627)) (node (lf 16712130775) (lf 7010429357724455305228) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 3892756491) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 8264952087519248678956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733373595) (lf 9371927886321861476428) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 6124994653782087483412) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186381) (lf 981890280943468608) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033746499) (lf 918833285130797108) (lf 5033746499) (lf 5033746499)) (node (lf 17248821457) (lf 1103466580228128776) (lf 17248821457) (lf 17248821457)) (node (lf 3522875) (lf 882806692101259286) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3416479) (lf 7453376409769309945894) (lf 1089541)) (node (lf 56628540137507) (lf 1035951068658057312) (lf 56628540137507) (lf 56628540137507)) (node (lf 990906280989769924) (lf 981901273039798326) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17114718439) (lf 7305586267904576503816) (lf 17114718439) (lf 17114718439))) (node (node (lf 253963) (lf 963864887586111532) (lf 8781560015069509140550) (lf 253963)) (node (lf 7449468967) (lf 963856087936090140) (lf 7449468967) (lf 7449468967)) (node (lf 186922681532436) (lf 7822338327135587500096) (lf 186922681532436) (lf 186922681532436)) (node (lf 2007261) (lf 8781325796003048243212) (lf 2007261) (lf 2007261))) (node (node (lf 117108525670533) (lf 123154362794038) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688377) (lf 981879282807029804) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 8412697198885266473044) (lf 15101304989) (lf 15101304989)) (node (lf 3490073) (lf 7305604288900155785236) (lf 3490073) (lf 3490073))) (node (node (lf 4228112411) (lf 1144019867797536832) (lf 4228112411) (lf 4228112411)) (node (lf 11953940561512599404548) (lf 7822284277342989189172) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 55531981545509) (lf 1103464382010146836) (lf 55531981545509) (lf 55531981545509)) (node (lf 3260743) (lf 8781541974282720559126) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 810733703893778460) (lf 891806191687614506) (lf 13221666949)) (node (lf 12416589961) (lf 1144039658134208523) (lf 12416589961) (lf 12416589961)) (node (lf 14027448523) (lf 1144034160575987766) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 8191093033839028895752) (lf 974899) (lf 974899))) (node (node (lf 1433759) (lf 98965375107124) (lf 1433759) (lf 1433759)) (node (lf 1369121227842879504) (lf 8265060165114212745244) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134423) (lf 8412679173491640680512) (lf 14430134423) (lf 14430134423)) (node (lf 1153061708313116862) (lf 7453232280287582666764) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 86871553228934) (lf 112155286781963) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356244535) (lf 8043699245025388494892) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364418591) (lf 8486511197877514797142) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211559) (lf 7453376399873705295892) (lf 3211559) (lf 3211559))) (node (node (lf 532509) (lf 963886877550231636) (lf 532509) (lf 532509)) (node (lf 8412670172895966150788) (lf 8265096207105371308084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808365607) (lf 134701181108260) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539285) (lf 765696606027989018) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1138699) (lf 963856087935844363) (lf 909823888732012592) (lf 1138699)) (node (lf 26941055131661) (lf 7822194192156302082076) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712335) (lf 1026926274868150330) (lf 1712335) (lf 1712335)) (node (lf 2007269) (lf 7305793433487435923464) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 1008905279020367883) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 8486484144393913319452) (lf 3959873587) (lf 3959873587)) (node (lf 16711950551) (lf 9371981922920320254016) (lf 16711950551) (lf 16711950551)) (node (lf 3252619) (lf 7305766414088694906892) (lf 3252619) (lf 3252619))) (node (node (lf 120407194837147) (lf 126450682773515) (lf 120407194837147) (lf 120407194837147)) (node (lf 1144019871287591070) (lf 9371909854331165917228) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202699579599) (lf 9150621008329054142554) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309873) (lf 738672809240461334) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 981902372551442443) (lf 11208532131) (lf 11208532131)) (node (lf 14027382921) (lf 9371954894725486215220) (lf 14027382921) (lf 14027382921)) (node (lf 1108012517094375590) (lf 1103490773108179006) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408225) (lf 7010510435711887654948) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 828759099599880230) (lf 1335429)) (node (lf 15369281699) (lf 1035947770123173978) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921869) (lf 1026926274868150326) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291503) (lf 7010429355525432049672) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112710479093893) (lf 810742500255236140) (lf 122058139566174) (lf 112710479093893)) (node (lf 846773498580123788) (lf 864776894657511452) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916691) (lf 1008926169741606970) (lf 14295916691) (lf 14295916691)) (node (lf 1144050661371723990) (lf 7674512144379207122956) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 7748434236364146507923) (lf 105562444922934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 94561892745260) (lf 34638307680295) (lf 34638307680295)) (node (lf 120410684874907) (lf 9371954907919625748556) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 7010438369321756573716) (lf 3326221) (lf 3326221))) (node (node (lf 846763051944411276) (lf 1008911876090232843) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624713411) (lf 1008905279020384308) (lf 13624713411) (lf 13624713411)) (node (lf 6778806307) (lf 134702523547656) (lf 6778806307) (lf 6778806307)) (node (lf 3309887) (lf 999900282413105174) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 8191291208715307974694) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 1117015861950873696) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 990906280989720716) (lf 1117009263874179126) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114718383) (lf 675614717875765256) (lf 17114718383) (lf 17114718383))) (node (node (lf 81605370723245044590002182) (lf 1008900883859898412) (lf 8781650087062056714310) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 1035913683047759900) (lf 12819243183) (lf 12819243183)) (node (lf 9003002017000365523092) (lf 8486421113790339317824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 7010456379322219577356) (lf 2089087) (lf 2089087))) (node (node (lf 954848892909928580) (lf 126452897726518) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414164371814629418) (lf 1144008871808286764) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 8486511196778003169364) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 7453223277486374420500) (lf 3293467) (lf 3293467))) (node (node (lf 6375858207) (lf 981896874993221639) (lf 6375858207) (lf 6375858207)) (node (lf 15369543875) (lf 8412580087702768582708) (lf 15369543875) (lf 15369543875)) (node (lf 6778560549) (lf 1103486372243030036) (lf 6778560549) (lf 6778560549)) (node (lf 3260747) (lf 8781559988681230073878) (lf 3260747) (lf 3260747)))) (node (node (node (lf 73735) (lf 85765531074571) (lf 909820590197129258) (lf 73735)) (node (lf 101166882275464) (lf 1117019160754192486) (lf 101166882275464) (lf 101166882275464)) (node (lf 13893198023) (lf 1144037459110920246) (lf 13893198023) (lf 13893198023)) (node (lf 1666396739890462770) (lf 7453232278088559411208) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187857) (lf 918833285130780683) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 9371864809538799108124) (lf 12953460911) (lf 12953460911)) (node (lf 16577650887) (lf 8265123235300205346880) (lf 16577650887) (lf 16577650887)) (node (lf 17249067233) (lf 7010528436916257636364) (lf 17249067233) (lf 17249067233))) (node (node (lf 188437) (lf 117653516009483) (lf 188437) (lf 188437)) (node (lf 34638576148527) (lf 9150503889449974857772) (lf 34638576148527) (lf 34638576148527)) (node (lf 105785658223678075989245982) (lf 9150611998930776129622) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326247) (lf 8191264177221939052564) (lf 3326247) (lf 3326247))) (node (node (lf 6510092317) (lf 1008922873824018516) (lf 6510092317) (lf 6510092317)) (node (lf 12027664488512300269574) (lf 8265105214304626065460) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 108203214782563847118798886) (lf 1103492970789290026) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490135) (lf 999900282681540634) (lf 3490135) (lf 3490135)))) (node (node (node (lf 614411) (lf 981870490002604060) (lf 936853188446388286) (lf 614411)) (node (lf 3020251149) (lf 8412490002516081475612) (lf 3020251149) (lf 3020251149)) (node (lf 15101206733) (lf 954875276826345530) (lf 15101206733) (lf 15101206733)) (node (lf 8523817079) (lf 7674755336560062316552) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 1026919677798285323) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 9150593952646429409308) (lf 1482805) (lf 1482805)) (node (lf 2040021) (lf 8265096220299510841420) (lf 2040021) (lf 2040021)) (node (lf 3326211) (lf 7453376395475658784780) (lf 3326211) (lf 3326211))) (node (node (lf 8043492070650799079562) (lf 136348770959418) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592305) (lf 9150566939844758159404) (lf 4362592305) (lf 4362592305)) (node (lf 9371954918371161194654) (lf 9150612004428334268512) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3473717) (lf 7453232285785140805654) (lf 3473717) (lf 3473717))) (node (node (lf 11476983971) (lf 1008923973604081750) (lf 11476983971) (lf 11476983971)) (node (lf 1613961) (lf 9150620987438333214772) (lf 1613961) (lf 1613961)) (node (lf 197919140266084) (lf 1103490773510832196) (lf 197919140266084) (lf 197919140266084)) (node (lf 3391845) (lf 7010555471708161441828) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p31078 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c740c5808e87db01b41f65261867607bc92fc26b0eca208c3ac9170a4bb3e240b18e64a4b705cc92cd1f104d5495e2c0858324ab128429352538c561b7436b51f1a3e21cf23cfc7f10f3d494681483231f35493e1758372a49b15245b747c38f421f0a925c47d086d49262ea9172a37f46fc135524788ca17ea922c28101ca45ba921c06304791c9e39380bea483061c0b6523f81fe48f622d80dc8e2b1c54049523b953a0d74558522980da48a291cc32322e148de03e872ea29f1ec43844721817e453c390523585ba0372919d17f0f6548c61cb840aa30f461c05f522f855e45c2916c7b30f7b20d43de522b810a0aec06e522989c20562913c0f701b9489602f80bf0e4220cc3848071000e45ca910c2e901b91ed620d846e8e4b02fc39087251066208c38487b524420f7a911c06b057a037290fc1b700f6487a910c00900e1487e084872986461cba312c0bf0e521fc440a8624a43b120406e472b8e5602fa90dc0bf0e4220cc3848070a433162490046f780be1bda90bc27505a9485639080be8de302fc1bf86f0a2e745cc11e481d906e207432f50f580aa43d2909c33b06cd4846075920f86fe0b62906c58908e1461e8c3823e8f3b204c3ce516d802e02fc8b686f2a4171fc43b45209821a481e03481c909ba05623d6c8230f59481608691c28f771e843dd47158e2a02fa901c723017d45ee19d80bf22f605b2876c0bf21da11b2900c0bf08e243b6876872084cb0cec13251ff8922150428651fd8a8236028fdc1c3057e0dda8fcc07d04c947de1ac8380a3eb02fc2a181e8a3e720f43c8c8370f2147c64098766a3df070c1648376a3db1f343d0871ea3d71da43f8871ca3d3020407b829523491d263a481e8a2cf123c8b347038e061f528f3c67f0d49479641e87e3906e1f8a414c82b1051478e39480bea3c31f7c3fe88408fa320dc3e851df82be0c12880c2f506091d863b0910105a946868d09170a2830e043c7d1410f1d47768a98302a3b71a242a486c6a3b30bd418151d785d60e2a8eac7830f56474e418849ea3a30c0c8e7c7830f5620c435351cd85ee0d841a04839907620e48ab51cb85ea0d043c7883b104a1a928e4c45d01b9471e2348580a38b03d43aa51c380d2071c0ab51b585ea46d28e0c267237f02fc8b68762a37b072c06e51bb83de176c12051b990461d62386c8230e191cbe03080bf0e5e054a8dbc0bf0de31c84378876f05b146d61819135068146ce41d878e901f203c31051b1860646ae8a986a48e2f46ac38b51af84ea099c8d6c7632357463416b5155a2aa1a928d4c0ef2321469e41a8716a34b014405251a380fa018c0f791952343099c3ab9189906a1d8a8c3d1890eb11d7603191948e2b1c8441987148eab020402580a48dfb1d543ae86f10dfa1c243dc9186a33f1c9405f46f7817e1c8439286f10dee1c243da9187a30e01c28cec0bf07c21c948cdc8230f6946663ae87f10f71465e3bb82d6a32b07bc11e5193872e13241f25191817e1c84378876f05ad463e04782d50e2e463641a8770a317021c22b80dc8e5f1cbc8c4c8230e491dde37e8776a30f00241f0518586fa0b628c1c8130e7945e68bc8754a30320cc3aa517f906a1ce23d8c8330f6145f605f917b8e7245b641a87228e9302fc8b687488303020c0c0475b821a055a398c73110261d6a8bcc8330e1145de175838ca2eb1bf43ae51738eba02fc37e8728830b020c0c2517183de08ea0c2c115030945be16a80bf0ede45b64198720a2d712f40a15169a1b21a8a86ec08303090dd633f90dc86e70dd406b83728f1b1b7431886d28e0b1c143c65135a26a1e3a101c201040619ca8b3c4b122cb1f5435387038e0620ba8b1c7072279458633f91570e0f1c1c41c515f85d645763758650a2b70d0432e850ca2b31f5417a87030f020c128abc67f0d8d4496892878ea2ab0c148a9c8270ef720dc3bd5151904e1a9a380c8290e021e9c1c047078e0e2094353514f8de21f14237514d891a12c28a5c1210609452633a86e30d5d451e32e8304a28b19fc353514383fa00d28a0c7070f4544fe3e984b0a27b1a2c363513b8f461e1641d8784a27312442865137907244d641d8778a2670bcc18251318a5e1af2897c14f0655207e40f865ea25b1204327512b8e8a1f4e41587d2a2531a4c36947378e061cda893c7e70ffa1e523f0c83b0fc1449641d8824a2471c043c4832aa243143432f87e51056207a88fc7cf0fb320ec3ec511d8e8a1df6415877ca2371a440a784cca2330d2c35e5117858a09c288ac53907a210da889c52f082610da888c58b105220ac3fc45c38cee170a887c6db0d5d4436345835d0651442e24684aea21307e41468270a20f139c272811ea1d70e8c875510585ae440e3aa910190661dba87fc6e121fb0d2435e50fb8f6e43e6409873083fb07ec0fe8672a1ef1a4c34b857aa1eb0c4c09e50f388d203723f5c8330fd543c6086813ea1df14d421f50ed90661f12875c08708be10622bfc087073e43aa2bdc57f01b215ea875c42908ae1062110c231044200d2874c53d21cf0d4435e50e58cca0d2c871c53d0d7943860ff82708fff20dc3ff50df8a6a1af2242c48501b9437635290db8d8a436641290d7907620e286ac6830d4d127e34286a6893b127424f8034a1a70bdc1ab833ea1a307fc1618244a19f1504866c4910a15) (ReplayFast.packedGroup 6 0x443a39cc085221110660438418815b020405640a9810202a22e2c6770b890c6e33d831a848b01ac1224271810a09c2391c08521c1055e034815682bb01a40ae40a78102029a052c081014902ae04080aa82b701a40ad415980d205622e4c6770b91171e33b85c6897f19e425f43198cf60c6218ec67b06390c5e33d83168d5f19d4357417f810605fa0bec08302f9060e041818284d301ac86841a1859a472205fc269034240d48348fe5035a413403d91711ce6059405f8f54847b1d8413340bf821a03bc6fc806902ae056c0e490ad017e09cc13a90090efe41f205fc1ef0552018c1338763106a1c8c05f845109c242920d0c269034208f43a58fdb1cd2379c81090431dda01ec0db82b5067607bc070826b0ed21fc439f906503161ce40028f4b04e609ec3bf90008e970aac3b68fcd1d863f4403c827703de1d2a3b6c2ab00f61db43b88e651bbe3b8c075803906fe062c0b2918f1e9209cc1408ffd208e1dfe1898055021a01a40ab815b0196138426b84e3028607f425e8233006a16941d6477180c606dc03d82ab00d20cec0f7925104d6055c0ad8763039220d439187710efe03ac05f80eb232a09dc16b51959e1211442708efe8eff0aac92c8e108edb01ec155901d1cbe498c76b475b80d21d6a11ec1a104d208f47ed8e692042410c03d81b70676017c15a81ef04d61d8c3b488350fe21c8c39f80e9017e1ce47a5810d00d2055c0ad81c920ea1144270906c8e7301ec082818902d908f60d08269047a3f4480e8e6500f606dc03181650e723d223acc5ab00691ce6086804f055601a40ad90470e7200f401f8ffd20a20c4c8b5473981d6138426e905320ba1bc6228921a8a871dfc40c876c847b06841348069047a018c2a18e4d02ca3ce4086815702b607247f781b101d601f415586f108a213847f4454383de018c03e82ab00d20cec1358763106a1c8c3b887390a8604340ab815b0eb203ac84bc37f05560b623acc1c9036e0aac74080ef017e11442708e7a8e730aac0f78105031246ba2a1c2ab00fa07bc19d826b0ec620d43b892111c4508f603e82ab00d2397c7e680eb036e0cec0b28f45021a055c0ad80c5039240f411e88350e721d8c13591a50022490211ec05f0e4602fc22884e1206d068613481a11fb6408482182b500f607bc19d826b0ec620d4391876510461d640db806300d2465483b85d520da0fdc83980f1017e111c83a81c909ce05720d0c269055646842a18fd1036e0dfc11e9097208d067e0d086bb033d425e7718fd100f6018c0349097021a055c0e4825520ba3ff43aa9244a12f3b8c7a480411fa2062c077807b231e0a0412a8ffc847b0dfc7e881b70556411c0778fd100f6018c03482551ffa417c0f5823d021a055c0e4905d0eaa45cc2ea83f920a51d56223845120b60fdc829423d809609547fe81eb20be03d404080ef1fa201ec7a48105008e08f41398755015214f40d186b507b31004328423d80c60b548b7877310461bd43a98759002e086411e83d90b7a414c1f990508a870aac03e81ef0a86425c76182770e95425e0f782ab212e3bcc92cc0e504ee062c0025251820604348d792498316062474e509783de425c13b827523eb09547665097855601f419d924904d5001603e833b04d61da43f8871d235e001404745438a863f740f7807d055609547e382750e974924133454383de01f403182ab036e0cec13587630ed220d43f887230e961cfc92891af02e2040c8fa82ab00d203bc1bf81e902ae02fc0e48543212d47d63b188350e961c8c03e8063055601a4924815704ea09540e4901701de0dfc8fa525181ea061c3aa827324931d8c41a8771247303bc90bc2ab05ad484e13b82751d9946be03e81b7067649640b651a1a03a3f341bf80ef06760aac814807d04aa3fe40f682750ec209aa8c6d18d0ec509a692e8269206a45c6834904d1fca01ec154907d04aa45c480490af01e609d485591a307ee1754852517183de0aa412a91af201109a61348fdb2042410c7c8873d80f606dc19d8109056a07bc191826b0ec61da441a87f10f321cfc90981d702d909a6155873d04d245c47c48ee3064646847fe8255208d4686072806303d60a04882823aa2e30aac03e81ef22e23dac758833b04d61d8c41a877104ee039416b5171864607bc03e8063055645c47618277234145c619181ef00fa018c155833b24bd09a6155901d1f9a3dfc76b807d036e0cec084827704d21da43f8873f031605b239ec2ab0e7a018c8b88fd100f606dc077904704aa10041fc905f1ffa416c82981eb088a49228b8c2ab242e3dac19181ef00fa018c8b8875910461d9413382751f8e09547ee521783de01f403182ab067609ac3b28763104620d43ac8771242e03cc91c81ef00c60aac7dc8fbd07ee08f42ea8faea42f018c155917124a20c8c12a8f7306fe485a39ecfcd0e7a03cc200903a8e7b3dfc08481b7203a0cec03e82ab24ce061c0b6873d10261d9c13581ed1ff20954814526781ea0aac3aa91a504e646b292ed25d1ce63e960b18fa4a4b701ec92d525da4ba397c930c1631efd469603e808104d609a40f68273234a3fe292ec2b524ba0c8c7b58f911c723e2403d80eb067607bc1358763106a1dc4907525da4ba39340b18f6aa4bb0ad4031807b24c24972932c6670c21498e19d80eb007209dc13487690fe2)) (q (ReplayFast.packedGroup 6 0x184205fc1ef00fa0fe42009099211647ac84a4037817e08f401b90431e963bb481082af1fb6062c0718df904aa40026fcc27b22e100de11e80bf201200dc0778fd103de0aa476182771bf100de01b91151f8d1c5e17a833e806f03bc01b8ee31cca062c12a871700863ff2828d1d9226a0cfa73cc42501211c5e15482551ffa0a0438b4037a0a200dc82f9074806f414401b81ef035a01ec07782a900c6057c82f8e111c4609dc0c59171008a099c72a8e7923120c4c25e9203028600a41fd81010ed639fa83ace111c7201049028e22a0c33bfc2ea8f0aa0bf07bc0778255234541460f780ef05524144708919923e94146077818b04ee445a80ac70900e14026804901c847b02fc11e90151e973d2c7344f9186061dec3d283809e9705940b18f4b240a3e4280ac23d017e1d247328fc782ca3d2490281631f113dce07c819d086a029a3a4d00904f21d22791c16502c63c8a11ec40104791ed615485d30eab4414921423d817e08f481090730102019c07a87b51fb601ec82182af03de018c0259077035a03c47b982730152106c41187fd0eaa1f140e5846d0b1241d23dac4470f6a072c83a4f73855e07bc0318267101246243aa92030396111c83a47b58882112406e82cd20f11d562e985d520f24694836423d817e08f480e905b01e63f4403d82a900c6012c07a80670102095482f8ffd0f6a09cc054841b035a1c843aa8f73039641727b9c4410892037416690608f6b07ac15482d70ee61d4c8dc92430baa414c1f99051009216f410c423d847a3f347f681ef01e609548cb8fc6847b01bc11e474981de463a1c3d21104e611f4054423da01202fc11e80c7018a03d407c8e7f01de06b403182a700fa0e1c8f18777230a0dc21c3c44708923a0474282998d9e0dea11ec0bf201208f43a480ef1b4e466472a83130532066c0ce83868ed71104223844508923a0473d8e85039601b48c94749809e06b412a8401010203bc0f78063054e01f43da87490ed51ed607782a70eae1d7c8c091890f9a1dbc133827304ea02a480a841b08e6079416c47498f6a019c07782a70eba1d24222919907f240323dac44708a20fe4859476ba3c61ff490587c504ce09cc13a80a90f6a40523a4d0c303964302311c77f0c4508f607781ad00c60a9c03e823d018e031407a80f91c4639fc0c4815f1c7205741b884e109ba0df473d8e8108a216243a4423d83de0a9c3b5826704e609d411e8e231caa057c0288e39014a02a40e3815d09ba14f427181a30d6a0d2c1b98f3fa18a0dc211ec0ef009608f48e280a904aa14f479f81a302be0d3c7b981c702ba405e27c83388ed7020407781ad00c60a9c03e91892416480c3b584011c46057c71c8069038e057426e920d1d021154742476b854e018c077807d035a4624901876b1c4639fc0af84471c724904740476b8ed61f340778255245e3cfc80a815f102e3dcc80b9241838e13740ae52319d0a174c741522f81de466288ac0eb04f2463a14cc31300a244540538147053214e41c3c3870d79487e0fe8232a42b19ec33a8338a4271bfc3bc5211a1322022862c2cd0da1426684c85d52115430e86185d50ba642cc8d290c4a41b0b3406e844108d2478c0dc8e80a3d7111441151cb8baa46ee1c883e0a35f1a6c36851ad890619428d2c2cd08ce03728d1d213230d468623e8650a33307bc8cbc2a704ea37e211ec04b01ea01f41be823d04e64714054853d0696068a8cac02f022e0c641195193859a03728c7c1ef230f0a9c6fc5009817e402472f81651e8a4814930443381f210cc0545115809e051c09e80a5015a00bc07c9115046545ce8cb8710870f0e1c19c86db06e545c602181ed222f023c8f58266a21f01f413a81ed047940260779029054e09548048ff8a21306e43fe50e1889211ba868c6df0d36159c368507d8f0a1de2834c2a7201309d40f68df9a35a099a6f3c7fb0b1520ae0728043050220aa38bc717011d377e41987729077043487a4799a3121e6241bc03b00e120660828818906b46641f048338e1a01c211ec2a7047900161588004905701e48c7471580f21c52411c06322e520860319186903f1a148e5481b81e611ba37ec0650df9206615891ae84cb01f41324817888e483240ac07f2461204e15a921e901b01948dd480b889a464a404c2af234501c602f807082db01ec0b6423b80c608ea049c0790125099e03e826682df01ec0b7417380f605ca1f0c06507c1023e03c808e881301fc20443df80ca0f7a1f2c06507c90f8e03283e282e301ec0b8424180c6090211fc063047d054e0308152880f01fc203409180f2024204ac079012909ae03e826a881701fc20548079056207a3eec82b0fb91e2641587888e8720dc3a146f590461bd2400c823100d1d4e41187528ffb20cc90a46ef90661bba3d5c83310191ea63d587a88f2f1eac3cb47838f561e0a3fdc7fd0ff51f9e3fe87e68fbf1ff43ef47d58ffa1f523a3c7fd0e8d1fce40c88008dff20ec37f47a18f42205a3f8c7a110151fbe3d087f28f9b1e843e647af8f421eba3bfc7f110291dc63f888088edb204c3f7474d90261d32379c8350de51d4641a87508cbf208432f46ff9036197a00bc6ff002d1bee37d80168df31be400b46f58dea005a379c6f3002d1bbe37780168ed30cec0db82b106cd1d8e031922e8ec3021488b474b8cea) (ReplayFast.packedGroup 6 0x165e0e0811502f90fde2e88620870f046c0be433d894214ac2b08520817f039c0228425012500de0be8181023a1482002c037000a40748d18e6502ca058c8238f491f120434903905d240a413415a80e91fa206b403d8063017e3b8c01c833d20b60fd43789052867b0434903905d088e486a05fc10d240e4174902904d056a03a47e881ad00f6018c19e905b07ea414c22887fd0e1201c401e80be867b013c07b810d240e417407484470b121cac3fe87cd0e1201c4236803d08363ff414a80a8817f09447fe4005800a03a401b90c3000a1d2401b80bf067a165c736800524b2001406f804d07ee0e1c3a445978162037c15781ef04ae038c0f081d503c638442cb8e39240a0434739833b04d61d9c3ce836902ae072474086c12131165e0278f7304ae369c39e8e73070a497c56580a50b2e388a19ec1ef0802206205fc005006e48bc12b80f11cfd00163a482af03de018c03e8037017e00140b281631e723dac0869205240e3f947f781b1067a3fb41fa8fe908a2478c8ba920b0efe09ac3b183610c8a3fcc2ed8626867b059479c81631ed648147f281b1021a481c7f782af03de018c03e84470b12478c393917524161db4135876306c2056c260855c800b02fc3a48037106e00143b2833d240a0abc0f7807d035a058c7dd8fbd1fba208c2e98fbe867b48240e5833c8ecb00dc3a480bf000a20dc157806300fa06b43b2876b039a043479190ad1eaa478c8ba875d02b6138485790a49eab11441fa90a49e47001441b876b039a04340d681ef00c646fc0ad84e10c8a3c8c22a8451216d3c8e85a8453218d1dae3ad81ad03de018c7d291bf02c63fe23b2c0370e9202fc00288370ed607247d28163039207bc157833b04d61d948dc8fbd0eba17541fa8fae8eb316b43ac476ba412116c0d682af03de018c7d2833b237e09ac3b391830f3a058c2c88f230d7e0da40eb81710a0a1dac2be4f238b22116c2c1876b89b23ebc2298fbe800b0abc031807d000a3c8c0d581c70396058c7dc876b24323eea7a7c03d00e13c8e0028837240a0cf2741c1b30b190cf615f816321e63e6a002c837055e07bc031807d035a00147418149021a072479190ab215a111c2c491e30e4e45d4905876d04d60cf43b1875d0d1e0cac0ad8787098213842ac90a50a0e176440e4f2383de018c8df815b09c23a16742844708a242ca742d0c1088a42d2741c837000a03640d682af03de018c7d281cd067646fc13587650e1a46e40b18fb9088a3ebc26c875d00e2172c01f83ed073a3eaa3b4c5e30bd219ca002c75b000916362239218800b06b40f780631f4a46fc00281630ed500160f782af1f4a0cec1358767230606b403191bf088216340b181d71f723d7c0b88445058214147d784d90b0a1b2c3b480f7000a3ac23b4c06d01ba00b43c683ec8b1b0abc0f78063067646fc13584410ece460c3ce876906d20c8c35f8fb9088a3ebc26c85850b0614142c6817302e2149c08181870316126c09f804f1d6120de7918f4f1d06441479182af03de018c7aa833b04d61d943868f5d039220dc0f780631d093d760b281ad1eaa46fc220833b1e463d74742c3f51d093d762c8920709ba15f4081850524b53a0e03181ef055e3d3c79191051e4606b47aa91bf1eba07240b28e829ebb05942208f2300d23d7474184491ec2481c1608029244e49427a7c1651e9d3a0e7418f5c9eab05947aa4ff99f763f7622a8fbf8c8a3efa7bfc67b0d793d7e7dc84491f7d3a167aa8f5f1eae06dc22891be9d07111c7af476b9f72111c7dd40bf8e9207bc01b80bf1c9a2064726876b035a3a0c15781ef00fa3a1490688229d0b191474284532489388e14b86bc9bf314ec35e476b9cda39fc7118e73055e1dac07b91168ed70abc6fc81ad222e369c15781ef00c601f4040876b2406478c8c4917504ce09cc052819d0336464c91892429bf3013c02a8e111bf23952711c1ad03de018c8df8447088a3a0473d873d1c7204340e484e702b12066711907902be45c440c4f458eba0cec766d2610ead02fe01b80bf0e9137e60c58df8817f3f7412b82af035a02fa72fc62b0c911d2601b8fcd0e92397c02f80e902ca058c7a28f7f021a48149039035207a3b34223845120760fd481b43a5874e0e943394ecd835a46fc00881ed22f63fe40c391e91d9945ee03e82b122f5498e1a78316a37f01f4158833b237d49868c4826aa2f345e49214835906a490a92fc19b0c8d49760a1853b034949660718ef2a48b0fd473d5241900e1f94285522f81e24252908c5690dbe4612906c5d32131206673988191c4547d60478619012147ae270815aa347095c823519988ca0fb28cbc4470ff93b369248ecd03163ac2766c1871d9a20ec0c58ef29d9b062c76650af8baa42ba8c9c6430d7944ee89d8380a30b18f436851719c72441473651179c22062c6fc82511ca944562d185c2a20b071c15f90f3870a0dc2862c62b0c1d430e7268fdd84ae3f72002c27f000942663228e84a0f3062471146478c8e1af283bc6e10da541d60e58370a0cb14e435e505f86a20a823a4c7492051410e15f81cb247d3bb60e58eeca04304fc0a38111062d40262d48610a0030e441ef4fdb8c5a03723a4c257006f00dc3a490648343071c03481a08e9300dc3a490469f8f490c00a83e09e970aa42e986209ddb0b34879423d8b46))) (q (q (ReplayFast.packedGroup 6 0xf92928c2b5037e467a922c1eb042d48c607b828b0151489e34386c4850f0aec14391f983f209c28f2c617171920e641c8824a31b09a412d5171a3ca1432197cfb51f6e174c7be4327864e195c19751638a12101a895c055028543ee2f682448e37460c38d809082db06d4084816ca16713cc0a150af857e0dc2826c085058a03727eec11b21b9298e379870a94bb07b413d91f885ab0a9c16a918d23f1292e22985d107c128e60e182c506e1288607b80a8940b1df43d349e986c2458a4e5c53d014606a24d4c48d23b612c43e9883e92ef0b841c6494184460c5a462c6e70d79223629986bc8e7312842914147821e05f20a0c147003a0502174c73905d227a2427c3c70b850ba6174888d109e297403d8079118a28e427b8a05024e12340c8912b096123161748fdc8e730ba4446884f14ba13f40ec8a3885d31ce4510884f14ba0ba4531807b00fe231451c8545215a1f943ee897713d213cc5028491223625024bbc2e914c6151403f807b215a1f943ee884f14ba123c84c897709f228124bbc2e914c61a24482c15f099923164278a5d0e72288446289a90dce0d2c1748a6300f601fc27b84fd140a27a434485531e9242643f3812b10822414363833306aa0e22462c84f14ba0ba4531807b00fe079451c84f709fa28144f486890aa63d243f388410d8e0d644bb4739a09a0d4446286170c32292c4e584131f3608f487d82c70e714136298884f14ba411e33a8f729ffb028c1514ff9844e3e6a7b9c6e30d79370e07c80a8867b104c19e484f85d2298c4278db5904e4512427c7e31ffa292c1748a6300f601fc30a89cb109e3dcc29790af1471213e3c88ffd1496185c462884f0c2a272c3f1904d00fe01e48238a2121663fe44f491710d7a19ec6e18db5120a028c096888ca2e31e441748a6300f601f4375922713513fe67fe8a4b0fc618544e5904d1ff20f1425f504785d2298c03d807f1e9242b44f49171147140de24687d1095d3ff67fe8a390dd2411c41387e31ffa28e47b986770d7a411c41387910fc63ff451c903713963dcc41290d705d2298c33f807b00fe213c462847f0b3214fc361850f0c36288420990faa45f126c25f522792ee48661ac8342a06f411c41390370fc63ff451c8f730cee445a81bc791109e40da7fecffd075e44527fed047104e1f8c03d904d243227a43e8879100fa3ff425752098a5e19fc2d184130a42482430552218c361b0a90cc2e914c601ec03f8ff9215a288429683cb097d483637582eb0c95482630d853f0d854816179835d0655468e1a386bca2ef1e4c3be9100a2e319e488b513f8a7e148a88bc6e90d7942ce30a90b2a20b1f4c3c950fb8c2e292c863c5a30c1542ce20989caa09b0484859904d13d1430e29784130a4142ce090807b00f242cc44681910e8a20a482350b382420ba4531867f0272241435388270ef642ca860c5a30796170a859d10112ed42be51090ad8a8a143a7fcc07b00fe122c24d8ff8a13301ec03f8f4920f3123c82ed13f0fc9416e32e8344a09b01ec03e9047104e1e443e884b11ffb19747fe504785d24514531503d8dd645da81dc6eb0d7940763fb87f90fa220a425886550d4d0ba636e82e89fdf04dc25f4f898b4e169401a4f6d893614827afc6770d79213e03d807d069a3db2174c62b1ebe28e417489cb0b1f11fc324451385b64882174cf5f147240742b5884f00ee0ba428986610cce1af430c88c50c1a09b414484850c9d144e36983550a261fa43cb8f8885d33d7c51c85690ad6144c3f28829109e01dc2c7864f1fde1b4c15f80dd05d240de30c88c4a03b18ac28987e510523fbc3684ffd868a25da7fcc5111441144e7af8a390906144a7f9c63501b9144e7af8a391ee6144c2cc4fef8d26250424f8a5c9fdb11fc2cc4fe782720c6a7dfc7930acf20a424f451380f601fc29f85630ace288450284910a253e9609681909ee701ec03f852b0a663efa7afcfa51ebe1e543f38f731fbb07644464f7380f601fc29d85311f7d3d7e7af807b00fa18ac7b986d29f7f28847a489e89f5718ac3694fa59ebe01ec03f807d1f4a22344bb8fab1496185430b89cb118a18ac36886d30a7e0d541a187950fce077c28789a9144243fc20986630c153eae4bb8fa5111a19dc7d588c521fe077c4d44fbda3661d027d5cf5f00f601fc03e86191396168c315860b0da23eac3694fa592ee3d7c03d807f00f201f47d28a4b0c2a185c4e588c50c560d4405186d10da61af46da8fab8a7e0d54209834314421e543f3850e9f4b3e944f4807b00fe01f433b86bd069e0d4448288c505ea18641a289cb0f2a168c31587e70c163d242098a209f4b3d7c33c86bd06a2231430c86171396292c1e885a30c56171c369860d058a1ce27cdc5a30b893dce1aa8f729f1301ec03e8f73868625da7b6c977120a3dae17a83449ebf1a4c52e867d1ebd3d868ff8f550fc93d7e4a0897700f601f417b83451ebb1e4c7aac8290d4d121622d84849e93123c2884f238d361b6273fc0630f72466c8ba919f001a490a736c52f0a4d388e73681b51c4539b67368f67037a3f9a736c1bb036e06fc7b64e23837206dc7d34837a34e1eca40cc3e10ed7453c038476780c2132440590fb02a51d9601f80eb00e11d262d4860a86cf0aac1bf91e30f3e0d9a38ac421008a1c5239ec04b014d1bc62b684a10a41) (ReplayFast.packedGroup 6 0x1b748c252e38b5217c2970c39f0831146e28d90dca5bf14240b952dd836a04240a952db80c206f48f152d989464b5e1d58672a5ab147487552d3855e0902968c52f081a1bc2966d2cd024a04ac57152cd952a049c5ec52cba596215c095886ea597049c09288e0a2430bdc0b59120a57f18c4959c6990da14aae34086a2a1fb1bb487e529d8caa195c95552978a6e16628a9d153060d4a4e19b92c6a4fb104c21e52658b42170a8bcc2fb02660c6a804c5450a153f7e1a880a3053d0f3e04c843a877f0efc1e780349f1b021c04290089deb1a549634a2d945a227a524c081010a08bc1504a2d8102021417082230539256e111831c914f45e4038489f913e256c45348b78f9e1f64266489f916e140444f49ff810e02149324973824e453244fc8b712e64a4c44f88d71196225495a80870102021404189d1011a08f451689ff144d28b652989d1019a032c040802d00364a8429592b313de0f5c1bd8a6b07620d8477a49ff82d63af245bc89f116e27fc465478d8d321e324ffc087010a08f44fcc61714a522de27c86e7145a27e41a58675116e438c49e49f993fe28b446b8a49254213cc4fc8878949329244e4c9c910a9292646b86e71fbe4a4c93b80cd019600a400d813f1e564a724fcc0cf0196020c4fc857d259927fe46b89ff24fa4afc96349ff91ae1b9c51686af0d2e1a4c4fc89ff0a8a283a516c8d70dce29247c6853f25924a5c51652c9810e020c29885249f1b235c37392931f1a4a5e34986ae9f1b130446b9277019e0334065837b0b063e327efc0cd0056091434a86ae9f1b02140418fdf21020cec0a78f8c9493130494988d7019e03340658083259215f4965869306f628b47ef908106c24a5c0b5889a945b292450b8549145929262a0855314914b3e0a78f9ea59b05ac7ef52cb91ae4b1a964c4c10dce235c95f86aea58f1b9c35752bf819e032c04380830cd21a4c2c18528a4fb1b9c46b80cd019649f494886bb06f60e2295ac53525694a5632f87d5095d49ee29d903a9ecb1b8435e4f338a7a10ea4e4c087010a4a5249ec6191391227e44f8087010a228c93d86850d4e209486b8617251e183c52c893d1173186c36248b38c52192a451c087010a08f244fc8a3113e22cc17b868511713cc6799818b1d2922fe29592b29173021c04286a7104e230c45888b9103a166c30848b9810e020c245848f1cda22e244fc8a311ae49dc79892a11172020c44f885502d63d940a788b709de21540ec88be913f0204041834b034e048409c849f113e209c3bd91009e6314e4486c8c31161235e19b890d11ae4afc9468f3111454b1609592c09e630cc47988331113e0bdc95e88549187021c04288c2a58704b4960d1cf0609230e30a823d11854a7694d928906764a7295fc8d7251a229a958c22705393a9e17981250609235e19b890d1d4e235c48c49738696020404192b092b7021c0428617047a25ca46bc33111ae0bcc4ad8865257b04948ead1d50609256e46b82f30102020c1a5849f104e1dec18281210256069c29d895a9d4f0cc47538f3186964972753c087010a4a541988029003604f494d9277019a032c0408ea7067649bc795d28f06f53a9e014801b027a4a6c04080831e56063c0af8ea69e5702040418e8b04ee09ec79882511e554aee1b08374927b24f41b08a58a5733bf413d900aa56f3a9c75c83231d7d4a760408083253a4a22775c27b04ea3baa7ffc8270ef64762765cecb04ee3ffa95ac087010211fc21d52b3810e020c2b18524a5374a6c0c5929b010202140c48e90a56314dc0d249c9810e021430b89c8a55f123c25852a1810e020c29692a091cb4abc093812511c94abe42d812b10e54a8e789818b1d114a7e348912e921b25fc4a4890d255e22540b58a27256214b44f792a305ee021c041812d060a1de43c090d70faa45345049291094229ac2948361253d4ac64bf890d255e22540b58a271292021c041927d0a4a149c504853f0916126c4f78691029e049c266911f09614abe1a5833124b94ab6247812b255712c4954c305254f1e0c3eb525d810200a400d808324b9243604080290036020c486889506960cc492ed25d033d4a960408085053d4a8624d8526921b4a849528187010200a400d808501060cc409e890d024a3a2c795827b1e5d4a960c380810052006c042808304a20cc409e890d024a3a2c79882771e5d4a864658081010a4a84465834901020214128829ea53b4a741918f13031e3a9a951c33112194a86170829ca5170d34945529f8a7e44f294ec08101063cb40c78eb8a51b0d24946529b810202140418ebb031e3cba94cd299129e0d6448f529986ae0d844db5297945a0d84499528186564a043525295847a185c444528d810202149465293a4f6228a4e4c23d13914a460438083094215bc294528f810e0214862528d85c20a7a945c22305414a26040808324e349bc93852858d0a4a12891d123107d4a1e940832aa50b0cac941c6a725031c1441851a38cf6468a93dc087010a185c93d527f8a8a143293ec0870106495293dc23d127949e683e832aa4ef00a40658156a4eb201c41f4977869225da939c62b0c9d49c679a818f1d7d49be0c4818b1d2d49b62a28966a4d71a6c36a526980a602a2933c205040e19ca92fc44b072e0f94916d22d0815496e03181eb0ddd496622783970bb6)) (q (ReplayFast.packedGroup 6 0x3d529d5c6db26c94ea60e18376a74f05a47b553a5806200840a153a3a55630029d0c2f3060d4e7e17182a2a73b1a2c1ae86c4a737144c32753998dc21b4289ad1350e2d4e5e1ac91e7224a1c5a893d1271e914e5634c85fa87570eac1cf85c2a4270bcc9099132a72744dc3625391878e49929c7c6a7271b209c9b0c77b0fa24d829c5d2a709614e2610583af0b8d4e168ee86a8a0f341e49c24d2b8a8a152469553878bf2209a9c2c48f201112962528672a7071a4c97253818aa6355a9bfc12722cd231633a88c4a6fb3dac89a91d8a6f70d64656537985c20a8a9bbc3c9087d07ce0f9849ea6eb11f41e38402a6e70b9c9a453718cfe3d729b7c5d522d14db61ac91b4a6d7089c2e45369844e1712994d329096d4d9e1fa85f4a6cb1a4c36a5363a3e61b129b0d147096146fe33f8685174927a634589e8a2f706dc8bd5195836e46fa775c10d23293b2e7758ecaa4a3018c9284767837a1d9a1fbc45307ed206e224881aa69b1a0c9a652df83724b7a93ec52f24f939e60738e78a35b1ba48d64265856209929afc0f1102d425e0779096901b112c40a42b385662032405c06510154d1e2219346900b0714402533780824cda88fc53d223d25de3758976a5d7045497550fb859643ea9aec35d22794d6e2ed82e88a37071428d4a49869a2922461c61911854d6636e92bea2531b6c894472385861c8a9abd35512e1001e2ed8006a6ab01ec03e8f6aa23b447418247038e06435283bc69b20ed4d4e33785f6a47303ac00346fd84ea48e2003c0070df94b4e0f792d2a6a315bc39c534f8dbe1b529a6c48d099d146e08e851a8e7b03d439e534b8936148a0a3c1c5028d45a633f91690d854d26375864ea68f0e4c20e84068a3f047428f90dc876f01242de83b6900b118428e8580900716ac208860a8f6314dc1a89116816707dc1224009888a17542dd81eb0bfe201440188010ea21ec48c087c907c2490c00480b3043218642375201855603cc900534580a602929a1c07b021206d48b652e78bb64b9a9a0c6650cc213b299fc48f095d4cf62d485f68e0f1c1c361533b8b2214142be53398c5217d2415c51d02fd1c6614082a910564ce41be87190ea6491417f8338a6730a040475337831e038c04853358baa0aa40778e7f07ca003c00a92eca66701b4035869d0bed4cc60338025003219ec33c81431b254396872853d097d4cbe374859888131ecc3de8408a65b01b4034932b8cda199c27653298fae1e0c18453278ce219ac276532583de208a3aec2af0eb920e641c91e6a6471a148d59132a643009400c867b0cf2050a4b1d10112c5473e8e7910083e7209c3bd913283e307cc0f886fea347009400c86eb0d7a468c1a5813c8b4316842e252f98cf64be298fc7bd0ead4c766f386c28bf31dec18445f58bf2199c2fa531b801e0f9298cd04504ee418a98bc18f03123b0298ac70322154c4e36e86bca6231b747af530d8cfe1b0a97ec4130c154bd63759118a23f028c21f50c983d64bb245bc69925f920661ac91568fbf0e5c203433389f21f7c0b187df21920ccc235806d00ce4c440b284ff08064bd41d793010d22123445b84b2800f005400388188fbf4324199846b00da01a403393131c7a4c3498084ff08064bd41d7848d261201a40338e3f00da38dc0358e2b0baa034406a8e3d0b061a4488f84cd0bee17e43ef859b0d9e197c18f8e32a6274324988814f26014c468649308a59f01a403392cea61f0d2c6fc53058e121ec41ef50c98dce0ccc235806d00ce13e427f8403075e0cdc357867d0d2a4c3498290c9223e175484f511f927e279c501848d029e447a7c8c2f31f214c3606a80d10d2e1a4c2c152cfa07e387403480672197057c71850b9804a006409f834f028540fe0b181651e393856120873102a50cce70a84f909fe40fc06880d50b06009400c8f2702860ccc85c4f2780d2019c7938e3d02be3892793c06902c6059479350b981a203542c190c901a601a4012801906f24c2485c816302ca432c79350b980d2019c71e83231ce940fe0688e1501aa13e42c190c900da01ac033930b259e40fc85c864504bd4b3e06880d50b0601a449f92cf1405432e19a8142a19301ac03490bd80ce39840b18f82a17342e485e85d3217d42e62ea85db219540fe036806b219242e42ea903ea6171a548a4530580da423a981c6c71bcf379c42052fb86ba44f4859c3811c4f1ea442149cb86a2272a70ad3050e961a4c949833500da01ac033802500324c2497d81e511ea42cc27f814325ea389c70a812b2606389436785f8a16701ac0348067004a0064715815f029e386485989faa5f71a4c3a59293260a0cd40358067004a006446c930b134e13fc0a192f525f6389e0368067004a00640a192f5025638842ea8e26a6171a4c97e4e1580d2019c012801902864bd40958e150646387a984c93703ca246a983c77b06094c1601280190e960cd427f81430d264a4c98292fd26054c16036806b00d2058c0b28f171e4217547945303946e07944d3530193f64bfe0f28990a5fb01b403586310bf14bee0958e18a5f30d3c87152f78a621af297ac9df03ca262a88fc4cd223e12ba3a5c6930e954bce24692f1223e446a978c12b22994bbe30386090be14bb615488228dfb1bf492142098cda19c410452eb838248a2974c53103514b9e15b9242a5cb) (ReplayFast.packedGroup 6 0x4d924a0c34d12815486a39878caa3f170ca0383beaa3b04b4880551b869a1af2a8cc2f51fe7049496046338c663fcaa8bc36f06da0372a8ac5630b31544e2a2913c8bf7183439185faaa23020c04081a4aa1f0d440518227273d10f604080870879543604180870a4d542e1ea943caa130b74317864caa0f19dc97a550581ea02a2a81c5a50786170aa52c531294954060b2815f1c5d53fe2f58672a9fb123c25a54a5a94a149c37881c501b953ee19c825ca9f32c9c30c8c2aa81b06a40d2810f225535b602b81429a6b503469a8d6ca9ab535467c54f589460eb29c9cbd7267e2f9a097c34f0352069409794f4a1970d649c991d88ac3158439c4e1da07e432c70e54f78c521832252c69d094953d60418034a0831ad40d44ffb9d96410476f82811ff5538604394e0a9e70d741ac8b1ea9370d5c5d2417982f2526aa78d2570a4953be15d82c10c1953b62d185a10c5253ae143860ca9d30aec13854e78382056273cc0451cf153960e0811502ad538e0e190dca9c30e7c01a54df8a7e20e2a6ec44d1d09508ea118c4ea9b70ea420c548d818a5232a6cc791103a141c1a0417582ea068aa6bc68b2409535665a835718d5522689b91d8a803168c863861103f2532269dd489280234eaa69d3d520fa4812a55c1770a454a1e33f92872289354ea558d52a9a3532486354cf999e0d6464954cd823219caa65c0c7018a0ddaa64c611298f18bc13854c58b8a19bc2d285a70636530e0978034a9830be417d80348867014c21954bf89c6135c33954bd8942529286dc67f21b51c1e33f87069aa731ec1b08c229a6b15246a94d2b9a5634d2a5dc3590d8e47cc1a154b9948a28a42a08a0aa96f14dc88b51698a7e45a2a5ac0a31e654d8e1ac93630685302e1ac835d181552ce1ac833ea96339ac0b28f4c9a6b34b42a98d34a95f1a7c33954ad98de0d8460b54ab86ba0d6460954a98f1220fa089c111022619caa53c53d087952962988520a94747641ac9134a9430bd41798c0ca93f25ac2a4895c9fff3ffc8f3519583de4652a4ec0970349526e2548522a933176437f54978a6e43f2180c301096940f6198903ca92b0d741c052d989464b641d65493891e123466954918d124784361548f8a7e4a5aa46c0c90b09522e30b8b1aa913123c2488d30a90f185c5bf54858c2a2d5aa41c6151795520630a8b60a4970f14925547f8d12053c9ae91e1a3c21332a3ec6eb104a435c8ab835523ad51ee23e915e9eab476c7aa883ea8f308741148034a8ef0bcc3458806a8eb47b423654718dba51c2a39c6dd0c624d6432590430c9145463429150a8e318c49f0546f85da121c326546da54e12d2a35d07d060951a6393876d0ab145c634484910aa645c4363546785e604ac182546582d2068aa31c59d103949362a2924ca8c34d7489b93d488eb11d490e44ab806612aaa2fc3350e951f7624885410fba47faa2ec65104a6100a954c12b2551516e0d181a528b3013c0a1545785e64ab29fac12b27e94fc62e185c507f64fc2a2ac0c90b05436e86d86a69ec31a0c7b050778dc241dc2be86d6a8a704640ad54518d321b4a9dbc4a3276d5056a0a90cea7bb1fdc41e93dc846304d4118831aa7bb1a242a493dca89f12442a0911aa89b14c482353e382564f8aa25c53d208d512623594478a7e162aa22c12b255d510e1f593bca8831434a1fc53f0da94e262cd93888df3460c37c5111a2221a9a93fc48f24fd50f611685c8a87708d4a1cc2f30d0a0ca2a1bc5db25d9103622d840d086d50d62a492f2a86719fc342868118d150c6230846327bd50be248911a97371a143418b9aa85b50b45f7854117c950b62a4854517b94e8e8f393a2a85703242be5429810602040d354278d4e509634286831831508e2488c44a843036c2be541f8c0a19caa0ec67f2581452e245865d229542ce85986c4a2a7454c353541b82424b028a5d14b097d506610591b0a82f471420147e585064f523eec7e50fba446aa0ac7dd0fc94f7e36d93dea827186c325511d87a2170a7f7c5451fdd0236046911ca8230d748ed540f809e03dc052540d8aa615146ac540b96922d1c8678b44a813154c6aa511d85e6049488e8190a80f169c10f85c4a80b03bc86454038e021a927c8c35d1f2150062468d52a76b4ed435153ff825612c29fec12b270d4f7636193dd0b154fee17191aca2a30bcc40e9150a7f311f488f53f782564e3a9fad2a9096d1dc63b887b8a7e7152436153f184a219429f7c20b075e4ca29f6c2f30d1e1bfa9f5c2ed0ca14fa666593e78c2e2d0a9c5c48d271644ca9f2c21123bb477424f51d185e647429f1d2a925e14d261759348a46b0bb491a53e188fa19229efc6930da14f76235861b0c914f6e235861b0c9d02b602880aca7b30b3c32653d784224f561798302a5af0ea496b53d38dc619229e8c6af0496192a9e7c051014d4f2617993c8a79b0b3c14d52ab8bfa4aaa9e5c12d271f4a749c753c984160c0a9e3c2610e7a0a8a9e2c45708c6193a9e1c2f32581451e8a384b4a7830b8c32853bf8762442a9dec69d0be1477617991dc9f7b3e947de9354a77704b484c53b99cfe0f829dbc69b0ce54ed641387e3219d4ece880830505e6303a9d8c69d0bf54de61a4937885130a243275387a70e1a9a9d7c13100694eb60ec8acc9fdf15246a743d38a720f4c7f74f558cfe)))) (q (q (q (ReplayFast.packedGroup 6 0x25743309101025637e44eb45cd8cc24bda2dbc2f506810e6618f8a3111ea19f43348a3f0732282ca4f82f51fe64b0443a8121025614c44eb8499897e0f141e589bb0c2a28021ccc32f098a00ec2a48a3111ea28fc18f867d0cce19a486a88270ef61f444c082f523b2440440e820b0242049444b8531093227c488583af0b6e171c52a432f863e00ec51888f50cd20cbc51f83990a92151e86a88270fa21dec97889f10a5a130e1cd8121093312fc1e283cb13a6185452a439ba20226021ccc8f514620c7c197892b14160bcc9428361293d0cbe18f8a3111ea0cbc49582f30d32280c37086bf0a7e0df433e806d00d21a9c9428827105a20941aa877b0fe61e1436b832d0c3608e411b83990bbe0e6c2e78fb4873306fc425805d0cb20e6c228839907be1ecc3db879d0eda0da42af910123b2126402386f2873719f4333806d00d23e642ee85fd27e22802197c6990a7e0c7c01d8a310cfa15042a384c3127e287c17990d5250a20943c2832d0736123419789e687370ad43ec84cf03e21bfc1cd8834898728c418f867d09861a9c41287850fb2133c2e682f3065a177e2ec91508b9b19f435388250fb2133c26385cd0cfa52622e6c06b00d21bfc2e68f84898f0bd448a44c380761504518853f0d4223d432c865d0986131c1978502898f01b403486e10cfa199c06a80d1125e3e6486a9285105a0d543f990770c3617742fe93f114350cbe37086610cd2277a18fc03b11ea198433488e7217a1b84197853f0a8223b418f848d13be238218fc8f511ce0cbc85e8a310a7e1b8433e86a7104e20b441287f30f0a454c18f88cd0d32240c33e866700d601a47bc832d064e196c1aa86d70c36177c2fe93f111f90c7e3ec867d099e233434c890300d2176c2ec85d5063d0cbe85e88cd146223d4473806d00d601a419784c7029e3df2263c8f5146242f419788cd11ce19f435388250f0a496c32e84c70659496e33e8a3111ea239c46686a7104a1f6488d432f919a1a6448188e70cfa01a419785db0bb217543518827104a0c7c26383210dfd0cbe4668699120601b4035806924b61b2c0a7832ea4b701b4034814f1f6542f601d88f511ce0354068806d00d2160c4878549217a3ecc8a9c14f119942f601d88f511ce243c2a48a3122a600ec473890f0a9201ac03480d501a2160c85e515380da01ac7d489030bea3f1630d87069f53176c9b74f5380d20c8c7cf4a3191ea28c4794cf290a053d0e0b491cc9e53009400c86ad02864b3a522c531118928fe01d94b90a9215144fa4a3189fe28c251bc3db07ba45b2518c6610dd627ee987803b03b222424efc52d12c7258c291499d94ce1524503496381a2009435e834b02f924e64958549129523d627888f49247248c30a893891eb1a6c34e869711ea258c52d496b825a12da4b1c90913d6009400c81430256251453380d301a201b4035897b06f644041b087791e863d4c86b85db244d23d634d869d0cfa23d448186a7104a1e1448788cd01a60344036837b11a60bdc1b090db0652174c2ed90a891eb23d449bd3f7125123d633e803b0d4e209c3bd869b11ea0d2c49b8963104e1f444b5944513e125ae2a2947c92c719f435388270ef6276c0958962926f0d2c3308531207523d6965913291771a6c03680690942291201dc93711763ca451f8fa9146e1a0401d89fb00d6019c27889df12d6096c1058a31133a0cc447a812b05e6454a522c56f09d928c6794837d14620ce24b5cf29147e0b3c175899d093e20c43d4838106ae25aa45dcf29147e3ea451b868100d6019c12f825d05c6082c45d91d111ea08ac5224fa9807627ec426c5a9266500ee426803a946308ac1118a310c2e22ea522c6171461284e035806705d6097a440c2f50dfd21360a78936807724dc035806d007628dc2fa861b1e52213451f403b9e5213042818a3f0d061a9c41287d9104e1f4401d888100da01a42fe85d30baa28c47db84cf09a254a424584910a7e180c509484d909a01ac036933c9427284c2968520909b1a6452290db06c225aa01dc93700760bdc4b5403baa4e28dca6e83db1102176449b82371e5228fc34186a3104e1dec3ff881d092a3ea4074884d00d201747e28a63007600fc18385c111ea28c480ac22b1eed3f1601e925b20293ea603480671c7d0c7e7e286cd0d963ea47e1831f09862072a93cf292a4e28faa6ec06d00d23ed2440c06900ce01ac7158f29147e1a0c260850311023de2941c52d0d7922060b2806b00d23c5c94188f5066204e44ce81d711014a0e7948a3f250624da531ca6300e14a0e179928306593ca60358069004a006479494dd09fe277ca97833511ea050c0958f16aa5f537403580691e523de2a6ed4dd126d3ca649b8f2929bb13e40a789fa9e533ca447a833500d6019c12f806d00d23e847cc85d5146e1a54a6e86430d5d3ca617f84ff11ea009400c89df028604ac036806b00d23ca479085d5146e1a5499e552d85ee0d5c194552b8dd60b9c325552993f6170c1d783cb2216277aa93c06d00d617d445b861b148a24dc95d896aa9bb01b403585f4a94f14fca6e503d8146529a1a3c3472079492e29c924a84630d3c11855258dc646829b2c6db26c91586295856082f314c40bc471981c21c621b3c1b106cd548e171822304c1545636f852b2a294aa697882f525514d9634986d1059a) (ReplayFast.packedGroup 6 0x3fe457d838d15fe4aac57e86eb11650e3619b86e7071924e61a482e70dd60e2a497d3152289245634594d291eb176c2e9909091a70aa491c48c58d16448c89e487b80be486a419c0fd00ce072c91e479b88960e5c1ef46f9820a06b40b7465b84e2081c30545dd82ca058c78d454b8b4618322a3c62b0c950e66315860c872b14b49a543858dc207d61a5838483a7074c01d92ff03ea0e6496743858cf237e20fac0d101aa0e6c1ca86e1063e074c0fa8a07070a1b542be839911ce24ac342849f0bba209c3bd895d0a620d2c061806b00ce473c8ec812b0416275c12d82e10a8e06a41e29268870b281c473806b00ce0e1449584998d0a196c8e8439987361b840128019027a050c990930e872b074c98041f583a6239c1cd831f00760ccc27f89d70e961b6c29f86d503ca07644c88875070624aca2b8a4513e9074e24c869107360c7c01d80d301a201740e983330db614fc2a585410daa0d540a78399108e13fc470848d06e2234c43d82f70f0e20743c887d1229a442c094812702460e541a0833f02de07d437c4399829e1b6c18f83330a7e1b541aa803b0a821a44179832b0f0e1dec3e892f109fe276c899831f0db60ccc29f86d5259614c406980d106e20d2c46241d38a0612641cd86bf0732074c419803b0cf21e6a43dc6e10daa0d5446982f7065520ce01d80d501a214b425d857d11da1504793479b8dc21af41a581d910ad078e1aa943e83a70e6c35f84990a060e64370867913f61264179839b0d7e140c1cc86e1029e1a4418f803b01aa034486a9285104e20941aa877b0f0a1f6436a832d0a7e15f415a911b09a214b4249914b07f601a403381d303c64b040b28e3b1c7e11142ea93b88733053c01d806b00d2019c19c92cf073238c47bc8121097a0bcc0f281d303c63e5c4d6803f250a23d415a836910661e6a24cc0d101aa12642be853f066600ec48a85030a5a079446c89ad12a21a0c2a383c5079621ec4c34915893214fc19980d101aa15f41cd803b0dc223344a290d5104e1f4497881d91252217433c852d223112661cd831f0076009401384990a8224e49cc88cd125e0bf448a893f09fe4aa4494493f8a0619e4296849b0a42180c3394939893200ec2a0806900ce0e642c481d903ca219c4cb853112a24aa44c584ff135a1a0c47a854702ca057c1fd8e3a91eb1a0c8e745478d42473c2818121245d1266199839b0a0619e401d81d910ba14ec984834b1ec90e6e01d89390d420e6c86a882521ae126448791db0a06076433c88570a76234c1ac92f511b1126649c839b0932151c01d86a11296152438383390c3648322a3c939073612642a3893900760e6c2a487070c361a8490683388a8f24e41cd90d5104a1f6434186a1029e140c47a8547147e50bc51448f58916126c51f84cc893300ec86a882521ae1a8406a80d10b0601a447a84990a06053c7cf8a3f0936151a47ac03b01aa03442c1894b00da01ac2a48707211e40b430d8fa90bea24fa24cc06b0a9223d48ed439b9272239c24c8121141619fc1cd44999272035406885831e4e1a8451f8503093614b424c49399272281c18f803b25fe4b1c01d8939140e0cdc97f4939807624e4484890f0a920cca49cc981063e00ec036806b00d224e434882f3029e25d4199854909fe27c4246812b25e23c8478b87cf0dfe166c2ec85f714c125d649c803b12ea299a49cc98101aa03442c1803b127226747934939807624e419949818076009400c8143130213fc4ce4981804a00640a1813d0a764c84090803b0666299c484897b22021de486b91db06b2468c4d6497592120bcc0a7896306c225ea4b1c6892246476a47acf532059225e17a941c90f718544d0479d8892079c390431f863e1e743098835807626b419986930d2e26cc416c54913211e7618f861311b21a8433e891b06720bcca0d92ce8daf0d5c2db465b8416096a32cc3571301184e0f2803a89970d6448a44c393220d74495439ba78624aa1ccc1e511b10cbe7cf81631cdd0c7e33e88f514620c7c19783990986132c5058a290922435441388250ef61f64266815f0735131e1a5927a898723d41cc831f146219a4263852d0996282c86a88270ef6130a265ca31065e1c1c30d806b14621a841cc88f50d3e01b42fa44c791ea3ca21ccc32f146200ec1cc86cb0cfa1a9c41787fb0b1611ac9a44399946200ec18f88f50dc20cbc33086690732131c2988962898f0e6433480d1004a05f4291852d0cfa132c263885d258624a2265c2f325964b021ccc67d0d4e209c3f180c300320e641a4834b014a132c495892f122a21742e6c16b23fd132e33e86a701a2009486e88250fb20bcc96084cb06aa173443d942f10e9173603580690312063c95b44cb85e619f435388250f0a0cac413877b23bd0e6633e86990d4e20bc3fd88250f0a209c1cc83550d9a162c07885cd09961f8c3c88667125624548678717080a098c30944cb8fb21e143f187910ef6017417983290656196450189750922433c8ff910123b21c5c26581f1072e112c02382af268519660b1806d00ce39f42ed8e868b9b27d449782f3225d0e6637091d6865f0c7c01d8a3111ea0cbc2e683988bbf04b489945cd8cfa17342ee814f10ba131c7f945dd925621d42e7c2f31fe51736370834b0b9a173c4958541125d173e370867d0d4e209c1a5877b029e)) (q (ReplayFast.packedGroup 6 0x255448c835d1309039604380850c21022e0458927019a032c1bd408b924e172c1eb8065010e020403b80850106085c93b89ef11ae388c0728e291c1238b471e8e390a120ac42288397031a38ec045840708420fec71a408b8562142419d87c10f7e1f0c90591830e564b7c0b8808b002209920c6c06501ce46720b6c0cf0196160427b858481cb4c2c93b89ef0b9602040148085010603947098e511cce0cec15887b70f6646248bf8a5d02da395c0c3818d21ea38923dbc0871f6a3a02072c1bb0b96021c042808308a213243db8e4d1cca0cec15883e3010e021473280811c22114403280770f66466c8c4919f14ba039472a82511cd11ede2e580810106202c3d9917f0f6e1ee4705833b02124b7a3dbc80b0f6e1db487c84c908a206ec04280831c8a042428492dd137a0d842af47b98b96202c8cd84510376019403b808305621ee48cf80e501ce391c727824b0c8a17d24f7c5cb010e020c7398e4911ae38cc3dc8e7491af140406780cb09f2160a3dcc4c90a12497a10bc9ef124e29ac2e583d71292235c4d8835d0672021c73983970896021473180811c1a252417f92771c66053c1f287b30f721d448ba875d1cba091c1258e531d96010c0f6821693df249c535894913de227c4d849ef86ba39aa4dec085010639147168e67101648cc96f49278d3218c497143d7819600a41eb941d124e0cd40ab8e370052006c0af916b1c41249e04380811c1e39ec73b8421124e11f421c4927819600a427c8157124e26f40a78e3687af27bc94783d693df00b400d8483256a49ec20143d794d6294c06780cb010e00b400d80831486282492b85810a5e4a844e883d713de0ec473b4a098106392c0438e7d221e15245138a09094214a2a0ec9ff2291506e35a93c085131ad4315828907314fb6019803105f9029e15080f7014d4fae1a6822305354f362b791aea78b14fc861489fa51a227a9e1c6b10ca146ae34291ab27a94ee617191a0a5cb16749f645778aee4b929cccae702562a629b7c6151a494d2e30a8adca68718d4325533d8d62121c9f553218c2a357a98ac4870ca14c3e33a867b02562ffa986c6b70cca033ca86857c9f2f03cc7cb53098b52183292dc62b0db64f4c92d864aa60340bc7d0832321054bfe2d486370c194b2e1ab90d30702098c9e652c7812e0a8a6fcc67906a237e2828c2f520a14b0e0898034828f39b40a38520a56f1a6c2bc86d4a5070ce412c474988d211843a4527b89f60f5a93ac58903d1499e33c9282a4b74f7c8219128a47b151498651e1891a1a248ed854923c1012e0259504a4730d8417b833ea43716a4a7b51ff885a013c6e151d78a7612fa8e8c6290e9146f635c86b703453af60c78ebca0f741ec2ea90229faf17547374cf780fa01ec7eb4c7999ee31e41b08c20800f114c00351b781c201c28a0d0d306ae45028d1d1a31d353cb67968e8ea347062c79b4f2d83163cb275ec1891d79454e017813ca25f168c8975151821205ba897d4ef247d448e9338270a237070c01b510f9cfa142473d50bda4ce1d827dac39708960f82789c2f70681386e0e4815c8bbb1774a808e1a9c2f3c4c0b18e169f3301f403d8eba9f2f0ab48db42d583da09d416a4f859d263a348878e909ecb1ebc38f4f53822a539a794c04d02853a1e22f83a307d939be73f83e1001f003c718c01510452d6e5ad8ced03b22b425adc1e503ae2c0252ac4550892162a518c4550c4d27ee0308063065922be1a482e1053522b62098e6c915714ac2b185228de704340ad45b1838e0572249c12b260d078e4fd8b1103c62d7c4568a3116aa124c5ad85c904164354413877b14a9124e59181e316be17f44fd8b111c62085410785b114622d540a789fb16220bcc0f18b5f0d0622bc45590d5250a20943c2832d056a490c3ab9151092612543794e3193f62c440f191dd16bd2d7616580b2915b078c5af88ad16ba17f45ad83cb16a60ebc5188b550e071c0c88548ad93f62c4445681e316be2c8c1e58b5b116316ec8ee48ad875e2d4c5188b5503c62d7c45688b12a4224bc5b04a55a3b22cca522d519166528fe221846e9463078c5af89fb162213c49fb8b529453016411941e394520cdc5a081e316aa13dc0f28b5883c728a44fd8b1109fe2d4c2468b230256053c179869114620c145b087790d261b6c3c287d90656078c2664a3185e60cdc5a0814f28d64812514c9fb16221d2c5b086e30d5e1a5c5918b5505e628a45a984fd16b2053c4b18361166528a6514850116b128a637186af0d2e2d544fd8b1116461d2ca1a8b6093f727ec5af86e313f62d7c19a874b16c22c8c357869716aa140427f8b5916a615240a7848d292251fc30d920d168127ee4fd8347168218a40f28b59143f120c37486489437049c25b49fb93f62d72500c5a90ce527ee2fe8b5b13e308ac7cd49dfa4ea1b1a3f6c461083115662ac816f22fe1fb24edcca506c231624e9c539087d26762d485f292eb4f14316860a890312048de438d9576267457d8acb071a209c3bd8f9b041608ac4ba499d933a2b2a4ddc4170a4126761c688270ef60d1c54989bb041626724ddc38d104e185c53e834715260d2417587910536098c55389bb06c22aea4ddc717157526768ec8aba93031004130438d871a29f437582eb2342186456b4975a3b22a4a49fc6eb05d622ca1c6c34905c2) (ReplayFast.packedGroup 6 0xd8463b493386ba0d64607429d98f20d7414e492d89be13543394927924e2c84598836116a1249ea798b2f06ae2cfa48fc0b304c124666a994d49227127c6324907983a0d8463a49019b9209ec6d848f18c2a2d7a475c4eb0ce523964728a77025629b2472c125024e2c4a46ec5312955235e36e92b691a314f421b48cb81de41a2461c1611b9905160278144917f107451f489b856e489242ac8550541221634a88798c522672439c65b0c1d21ae247905d0a151f061ac835d18191ede2c087f101b910f66208c9506ae334221ccc9d189a0d5c66e44098c5e192a14ec359182104be371928f0c56496c9ef86490a7e1644199408b82720d3c29d9428805b123c09384b080471edc42d808b003602040158023005a1edc097853d10d5022e21e808b010a0a744518438853b10240458a2d0f8221cc14e92a10d4203340658371251221e444d88851309226e14e80cd01960dc494492a10d424a64442c8bf2522140a43fc49f224a434a439c85b13911f0651688a3010a486c439440988121f043db4873811626942fe89aa90b70204042928a8f830204042928b10d51ede451843d0116021421cc9010bfa486c483440988fa4ad4204887f03b2285a204c087010210e41e3801b005210ec29c813f0d6619241d792b50836022c350808310b61f041f885030f6e1304225840890b7186c045888510e6216c99f86310f9e226c86b923c887b232c27d843d03b2022c04288a3243628d42fe8a3a8f83021c04080832492230c0c78ec2887b228c46582ff0102020c468819f0a761f0425e843d10d52346042921b10b5232e45182ff0102020c00d80290286067c472808b010e0214862921b119619fc9c793870b762792465c08b14ca17f452c44098f360e5c20448c3810e020404192491e71227e29c83d10879223e040808520bd215600d802b10a9222617591ac90d724f446181e290cb0d3c430c67b296d216e045888f0bfa222214ed2a1004602040168029003600ac09f81430a6204ba045c08b10b6225414e834f2a2214f44e888c30c2a2924529429d81160a7442d8895148649741a581e51361216e045829d03b2290a42ac2e30465202e36e93e08fe3033c0658087010653c2045c08b019e00b47c684f907d91d2e13d82771e790a76280829c87af0b8c325429da56a120c4e888c305c6506c95240e18072453c8db408b9f1a038406680cb005609145168371011625fc4aa8979066a1d2c4c2887920f5022e0708a2d01160f5c4d8408b9f1a0334015824501c249dc04580cb01060df41b887f107ae25241ab8865053a216c42a880a90b7038404080830626067c9378894853b03340708f8d00560914045806f04ba08ac111829c8fe303847c68a5f07af0cd4a0e42658cd619bc2f840e1811603841eb82e3254a099435a8a530ca211f430a89d087af228c04580e1053b27e4465416d82c63e52070c85b019600a40ab83d7113e033400d808306e205b409e80e111ca1fc414e887902c23d9a14ec1d711350386043808100ee020c4308e8b1e723cd479b80e100720ac40d8844b10f505b6066889f01960dc442d802902ae0f5c040801b0106067c090814325421fc40b684f3053a26144a78a0f06ae053c7b3485b819600a40ab83d7113e01bc040801b010621ac0cf812110b6050a435c8dd0052006c041813d10d6049470b487986b20d7448c48659fc617547e543d7913e033406580810052006c04183d7033e04840a1837125421fc40b684f310b60a744a78913141e261417b835722021a440a79278853b2194065802902ae24644b0896706ba0a72432c0cb0052055c1ac8865126624b42a981631f4d21961ac886511e20a7447548658d1644043bc81630f0a481242dc0cd01960dc43f888dd123e25544db82f5220241f442d47f18fe24eaa42dc68b06c20cac279814f13290f5e1eb801b005204f4040808310b61edc06580810052020c43284f902b223ac951814f11a1219643c80cb010200a404181d709f213fc0ac8995131e4a8c26492f3123d216e00d8029027a21e442d886490f3032c014833702ae40fa42dc0cd019600a40ab837110c20cec42d4861810a058c78c485b82c63c7a42ac5d502c63e8a405c05f010e020403b80850106406c7e58ed3206a3dec8198ff703da038401c8109072e298a3f8c0cf01964a8427e84f30af91f061a8925c8f7f1dec9ea47b9a6323bc23dbd3172345022e451808a8c031b8c325429d829e154c7d3426581020214958408b819a00ac045826512923e3452f82450f6e1ee444f89b10c020204042907b04aa0a723dcc0cd01963caa3dbc2651f1a297c066802b048a032c4a482eb04ae26c4300837120f518061ab897e853b0a747fd88ca884319ac9a942658dc6099419a842084cb1b8c132842193fe1aba132c02904ca108427f8f2888430204041819e84cb021412b808104aa0a7412784f904ca0f5e27f88e484cb006c014813d0196055c13288611112216c42a88790422053c78a42658102020c94d8f2d234617543ae86010fe21d7a10bce8d0b7a3a620c6c5830a56149a0b8c2eb0dd60f62045c08b07ae4a3c0b885d514ca250c066802b048a032c043808100ee0214041800508960dec44f89ab06ba38347248e63035a038c157932482e303340158245019602140418e591c860dec72e889f0676))) (q (q (ReplayFast.packedGroup 6 0x102c1cb839318f23a6a0eec44108ce11a42318e9b1d4213a474e418d87ee3a3c03181151d1601ec17281b703ba17bc0c6844108ce11a4231872b1d363a8474e87c309d3142440a418d83ba17bc08a8e8b036e0fdc747807b0232045c172858d1b5e13ac2e587691d3613a4748818d0c0e3a8474e84510a122742274c2e503de3d120c6c6050c0e18dc339869d031a13a2275c029004a163406e81dd0bde045474583f71d1e046408b8031102213ac5218e9c89d700c40ee84eb0eea3a6c2f781151d1601ec17281b707ee3a3c0318117023200a4012858d01ba204439587c3072e018c2c68daf0816141427486730c0a28c2274c6cb09d21612275c1dd0bde0454745807b05ca06dc1fb8e8f00c600c408b8119005200942c680dd10221cac3e186f72306040c6d78ea1193a3a7428492df06763a44302867308160e5c74d84eb162532767458a4380c6181c518d1951d2120466d788111d4211442268e9b1d3a23ae589860311d520462c68daf0eea3a6c2228e9f1022112c74e48118912180c315867309d2160a3bac4e716251bde0ee85ef022a3a2c0db83f71d1e018c03d8119022e0b946d787270dee3a843ba844508863a6c74e84e70ed23a1a3bac1dd022a3a2c0db807b05ca0fdc74780630bde1c9c01480250b1a1bdc75087751d3e48fc64e46f7888e114452145ef804a00a42c680df01e2037422e8e9e83bb045474581b707ee3a3c1728103004a00a42c68ea50bde037c07880dd1d3e116422d8e9b1d42176c36081dd102228c20eec0f11d3e116c75084571d3a142405a91830eda05bc0ee855a8bdf3a9408a8e8b036e0fdc747806300f60b942f385ef233e466c37b84c109c23a6c2ed8e3107c91bde08a8e8b00f60b940db83f71d1e018c2f791e30efe386c75086f71c4b174c75146f78d820b9451845ef822e045422a8453089e3a8474d8e9d220e3a1a2f3c58d0bce1a740ae45e78232045c6d78a0087ef046408b802f1b5e09141fb8e9b0bce17bc33943f79b5e046408b802f048a179475285cb022a3a2c17283f70dee114c0788e9f08ae116c74e8ea1072e142491683e09c131ef420546f794ee1bdc70343f79b5e046408b802f048a179475280250052163406e8e091c0e0fdc07e8e9e9c1300a4012858d01ba037c08c8117005e091408a8e8b05ca1bde6d785e51d4a114c2e5807b13921bda172c2a51c123a9401782e50c520912710ce9f01fa294a704c2e5055a38222f2c5e529fd0b9674782a91d26163401482a51c420ad474b802501ba0abc748802f0ec20b941b84e219d1e0ad474b82a50b1a0dec15b863d1d49385e366941e9c171b44333860a9bbf1afc1bd4731856e13242ed873094d745d4969458d9c163a7c6ef84471d4216347108e068b1b16345354ddf9c163a7c078858d1d36377c1fc8e069bbf38946ef8e171d1d38962c68e9b1bbe3a3c0d583f11d463a6444d803f1d4a21ec70ac07d00fe38547484e23807e21ea2c6ce0b1d3e388c74481c11d1601ec0d58ddf1d1e018c07881c71d2e0ad40e4858d1d41388e7058e9f088a377c7478063035603c471184c91d42072c0e28e971d160ad403d919f2336058c70383ff1d46472c74c4e239c163a7c07884451bbe3a3c03181ab1c463a5c0e18e8b00f63894714919f23360f8a714cddf1d1e0aa474989f982c627e2712cddf141e3a3a711ce0b1d3e11140788ddf1d1e0ad4507801093f327e47034e0b9c1610047034e0b9d4603a47058ddf1d1e06ac1fa8e9b0baa39bc70bc2b51d2e071c70b489b856e226a705ce211c163a82710c1c91c2f058c7444e158c0e3a72705c45107ea3a6a6efce0b02c63a2474a82471d1a00f41258e93038e3a5c0748ddf212d384e15682d89487290c74d4e0f89920f8a706c1631c1729dc7034e099d2632be1258e94993b483c7494c7987e23a62120c06d0046037482682a505920afc7488e8f1d2607bc12092430ebe1e847a54b3f8bda2c4e23383ec842f3a641c8821687ef09341fb8e9294ef093c74a4a6b87f23a6a532c0f3117d090601185d50ba63a6c8d28ea4802306ec030832314ca467c39791b900220902532c00b001a3852003c0f3054a0b241628e8f1d22001c746875d22061dc2531c07d03de4bb252ec2a5057a0afc7478e9703de0c8c398c2410e624b7252cc1172999294e0b18e069497058c0ab8e8894870fd474f4a3fa1e63a5251dc2551d1928d603380fb01b928b603e82b1233d289e22e86cf0b22160a50bc1c902b1283e2ea8ea2941300f4076483388a220cc75040ed81da01c24ffce9313f3095c74a49ef81e611c24f2c5d524851dc613a82d6842f174410b8a4b0ee217fa4e8c0630e56208c3e180150815203e03e9324800f001c40748a7802a4b9a003c0f3056e001a419c44b088a3a7474f80871065226e2e987ab1135203e703825584aa3a523d5c003001a229a1fbcea3055a1744222880f055a03cc1fb82d70ba2200430b85fe87ef0ab43b787ab07ed27260d694e51d1526f69738e9a936f176c1c8845307c926c68bb85b693570d443b0409786a2025c0d449a58c2a2f524cec617290126565fe8d47271e36324b3c96711c925fe6cf81631b9925e617193ea92cf185c96649619d7a3cc24aad37b19e1250e49389430c2e25224a7cc7919660d5c634494998ca33cc1ab8cae9287185c499c933183e) (ReplayFast.packedGroup 6 0x3a4474e82c70a3a3a942c286090bb64e5417441dd89d63a3c08a8e8900c20b948cf91b903ba3a9416387631d2107761208e9b05ca176c11f41d5802a3a2c1208e9b0a0a14744068e9c831b0094014858d01be03c406e845b1d3d05ce0b98e8f022a3a240de82411d3613241728caf1d263a54077824f048e381c746803d00e21c4c161887b0f76172c98d417382e63a4c08a89f91d1105ce08a8e89037a090474d84c9266a3a8a007ce7f001e0f9200ac173002a3a9408a8e890052163416085ef03aa005475281151d1206d403d82411d360184172844108c611a43958e9d1d421eec0c64173802a3a9408a8e89036a01ec1208e9b00c20b9474980ef03ba1cac3dd817308c611a474e8ea1031b0e5c26483de82e73a4c07781151d1206d4172807b00c2077439587ef09d63a3c0c68e9506463a5c0b980151d4a163414c8ea106f6090474d81151d12132400a8ea5036a00c42c68daf0d7e1b242af855d0a0a142474e841906e20e0c35e858908563a7a0eec1151d1213ac747818d06463a5c7498173002a3a941208e9b0b1a114414c8ea0831b3a4c0b982411d360454744818d1d2e07744198a5283bb3a4c0c68e9701de005475281151d1206d403d82411d360b94081858d0e5e13042648ea108d21b3c51385830b2619420c6c17301de005475284eb1d1e045474481b500f6090474d806105ca0094014858d031a480c8f1881306ce1ef43cf84c109923a4475081dd01ba181c74e839708161414a4686bf06fe0daa0c6c2411d360454744802500521634273417381de005475284eb1d1e045474481b504823a6c17281030b1a0b341638e971d220c8c19d818d06ce05cc22884450a0a3a8474f863f0b22471a00ac4eb1d1e045474481b504823a6c17285db08a600541598e9301de189419183f71d2d0ace00a80db04823a6c2758e8f0bb6045474481b50206163415d82bf1d223a5c0f78a5d06760c8c39884c105661894750875701e245fc74f933b02e500561208e9b09d63a3c2ed81151d12163400a80ef0bce3a4c1918a3f1d2d00561208e9b08a613ac74785db022a3a240da807b00c20b948f1872b22ea1eec31292e7002a053c1f2462584823a6c22981151d1206d4172807b09d63a3c2ed88208bcf090474d81151d12040c01280290b1a037c07880dd1d3e116c22b8ea10ece3a72275c1151c1a3a22274c6cf29190d9e08a8e8900f6018419d836689cf11042228e2101b911263d5922487ef0afc1628e931d2203bc40743e181de298a1c9ca771d1d0b5608a8e89004a00a42c6904301fe3a5c91183231d1d0b0e17282691d2201f443d4241822a3a241fc8a5283ab28d4529418d8e7646e40f78323047504561728103006236bc08a811702323a2c03d818d0482075475282c1059a0b1c1658e931d2e3a4474780ef0676018c2f382c31d361dd475088eb1d3a4b7c226917c858706340ea8ea505963a3c16182c71d2207bc1728a0f24850b0e0c681d51d4a0b2c74781151d160b3474b82c71d220cec0f782e51d9907560c681d51d260aec15e8e911d1e0b0c3ab82d50b961d7216ac2c30eae06340ea8e93057a3a3c15d8e9103de26f40c681d51d260af474781151d160afc74b82bb1d220cec08b861b01b600c41f691071e463a8475186c10ba632ca161c1151d1606340ea8e93057e3a5c15d8e9106760af474781ef05ca49820eac2c31d360754747818d01b600c412184e107d90b0e0ea8e8f0586381c02f81151d1606341648e9701de090403d82e508a6478c3bb837f01de384a161c1151d1606340ea8e8f05923a5c1618e9106763a5c1bf80ef05aa092474641d581de090408a8e8b00f6075475084550726381c71280ef219228ea1c9c24111363a8a0eac58d03aa114c74d84e702b9075603180ef0482063408a8e8b00f60b948f1877722ea075484b8e9683ab036c06382c51d2207bc97381d51d35090608a81ad1d1507562c682411d4506361c98ea5005200942c681d501ba063422484871d3d063608a8e8b035a06341c98ea5005200942c681d501ba037c1fb8e8f00c601ec17291e30efe0f84313418d831a3a6c2748e9d0b96138474343e18d7e0f820c6c3931d4a00a4012858d03aa037406f818d1d2e0fdc7478063022a3a2c03d82e50bb6114c0d691e30efe377c31344e987263a9401480250b1a075406e80df07ee3a3c03181151d1601ec172844f07c21afc2748e9b0bb606b431244e987c2075408c8117006236bc27483ed0d322802274c3e10d7e0e4c752844f005200942c681d501ba037c1fb8e8f00c60454745807b022e0b9426091071d4206e428487270eda157a1c9c39307c316340c6837b1d2d0e4e01480250b1a075406e80df031a3a5c1fb8e8f00c60454745807b0232045c17280311b5e1afc36686cf0ce63a840dc86031d3a113428487270e561db43e1855f098216a42058b13072e3a6a0eac39307ee045408c80f10bde3a7c22d84570a523a2c0788e9f08ae3a7422d8ea10a121164752819f0bea3a3c0788e9f08b23a6c2ed81d515ed0e4e4e4844107ee3a3c03181151d1601ec17291e3233e1cac8ba919b0f860774752839308be3a6c2ed88a708820f821c9c1151d1601ec172844107ee3a3c031872b0f86077474e8ea5088201ec17280630e561f0c8f1877f0726142475084651d36176c31043938882)) (q (ReplayFast.packedGroup 6 0x476a71ac36122793136342867f189935ee69a8d7a9c1f11447074e318d124fca714c08b24b9377e6ef878c8fbf112c3ef471b8dd61c6a713c4452001389636e8faa9c43032c9864e15807246da37cc1890df1384e2968f6c8aef1a6c2bb4e0d80f23e620c2c1c10309381e1a794c49bbf22dca394daf803a3baa206c52f081935ae37193e0923f247c12f4d5380aa450a657c1f90ec132760e1904c98f30dcc84145a786ae294a1e9c3d12a06170c33685a723ae0f4c9d74c578f120ca257bc6eb05de4c5253bc14f14c529ae2a29302920b123434186a7104e20943e887d9120a4532531c36105ee258a52ec61b08d64c72529c2f7253d292e344835923ee389c3634a438242519251fd40d054506060e1818088b319e422c4a3b8dd214d47f6416d82da39aa51accd1025a2b42513c575144e149429081c30cd21b62518c0dd0ae618f401b8a278d66382a01bc0370a49283ea52841501ba23762b888dc9403045c17e49ff8906140a4fcc5a3109d274603e91c09393053c19649bd9ef2058c72d49b785920912475c16b1e25235e0c492ae914f0d54789489b86c22cf2446c2f7103920ce2b788218942430a180c7d10602207240ac44508dd0ed602283b51eca0242329c59b0ca622e43064813837619b44564811918a20f43bd815f2201203e1ac91da901b1bac08d47ef8eb218423e1c4dd1ea517ae2f585e504060bf21bdc2cd0d9e072c1bd47b589ba386a3d5c12502562b121ebc6e307ad051e24d8413028e12fa0c6c5a30376172493e8051051e06323cfd51711ae18ca3bac3c70b911db62fe868123611d9e8ab8763907a1e443f1915a82fb05f40c181c50a411d7e00f802f027d0c4e189912a8eaf3cfc36a4731a02e056a397c45708311cb6226916281db03b422293048e53069402781a28e370d24933417f821e05fa37ec6b305d61942110c4a9094e088237bc67b298219ca366c62b0d931a6c36e86d28c4f302c60c46259aa631aa2f7c6190c2a2dea2f3cd150c322dfa2c6cba517ee2f943ee8bee8abf34d46c3455d8aca23722a1c03304e20b1c40144eb88264312273c04501c6062c38d816e896f15ec0e5878c88bb1ba486f44598dd22232218c225273d102e8e8921b21d64bba1fec6dd05ba4d0a1fbd51f280e3e241df943c87cb4f5489b939c87271bac173865086d718bc7ed436786ce1a14627436786d60d9c86886830d0a310a1c1c35103450dae33f868518ad0d9e340867f0c5618a46bc42e5824e04ac54942d588f643ba161cd510a9235aa15fc1c521b90ace157880e854b04b48ac84b6850b0a142a18302853319eca8d42558c36152a127c34f1fcd091e30a8c848483105c305423fa3e205ba10bc36105ee053c9434201a39a0d840b4913f22c107768a2835d1062436c3d4861b27b20e020eac3af125d06ee2098610831b029407c911282e7089c2d0411b86960e2a08ac6b32081040e0789196815710b405540b1886249a200ac5890ab9001e00a8e07000e1634525401593fe095475181031d4a008c03380151d3e03f42c680b108b2037474683931d460a9407785d303d6490c3da91b904ea1dcc7489097058a3a5a081cea30046019c00a8e9f01fa1634058845901ba03bc16782c7059a3a5c1bf82551f0902c600a8e9f01fa3a8c01180670b1a3a6c05881031d4a117406e82cb058e0b347478e911d2e1d748dc87730dfa28ea081ce9b002a3a7c751825507fa085a058c0fd1d46008c033858d0baa17447478ea50596472200ac3931d46001c2c680b11d12005408192291d35040e15484450baa27bc3e4919b23723f1a058c2a901de3a8c0d783f91d3611147eb4015800e16249038ea0802311148dd400f84020912003cdaf04823a6c00a8e8b02360474003845308a2112c2228ea51d423a7474f86030ce61b2c2c88804800f001c0b98ea1031a07742758e8f04823a6c08a8e8905ca06bc507800e800f07742758e8f04823a6c08a8e8905ca075405881bb1d4a176c0088e97057e0b147498e91000e1d7474f875f0f7649644db8e9d0afe3a62058c0db03ba13ac74781731d42090474d81151d12040c05880f101de3a7c74982d505820aec0a98ea51d221ccc2ed8a6a837707742758e8f022a3a241728103059a0b1c74b8e9103760c8c91b41d583ba13ac74781731d42005474581151d120b94081851d1d3a01fc0ea823f1d4a0b3474b81bb0e5108fe00a8e8b02e63a8428e8e9d0a0a07742758e8f04823a6c2ed925e83ab036c0ee81731d4204547448103016203c40778e9f1d260b540a9872d0f7a07520eec4eb1d1e05cc75082411d36163426081dd01e203bc0c68e9f1d26036c2c882d505820aec2be8ea51d22176c969931f03a9077608a8e89035e13ac74782411d36077474b823f057e0b141668e931d223a9403e81ef286d08fe26082471c2a08fc752424789d63a3c0ee8e9704823a6c50784eb1d1e005474581151d120184172802f101e208c74881eb0ec228e4746828704e60df48b78e9283bb090474d81151d1213042758e8f064607747528e15141e0b9427588211d1d07760ee84eb1d1e090474d82e50bb6208411fc2411d3613ac74785db0c3605cc75080151d160094014858d00fa01fc1748e911d3a118428e80dd291a18249ca41dd89d63a3c0b98ea1002a3a2c1208e9b0b1a036c0ee807d00fe) (q (ReplayFast.packedGroup 6 0x38f2746c07900fe3b0a745c51908c2536a744c16b22e10f8e22983e2989b1a0c62640938886107c23691ed0125127624e84be84cb0f9c132444b88963ebc2268fb2889711442258fba9d03124466345858b0a15f2253c4a9094e00d22c2c5850dbe1b4a560c1d915811226244864e92b716b4137860c906f0d344ad40bf9c4e20dc05f4e7f80f644224f2c1eb13c9399e07591730ec920467338811158539f65fb855317bd39a6a048d809cc7444ca2490c29a4319e48324c8f893e43649ce4c6f80ce013496148f5a14223d4817474b8e96001a57fc19f25d20612572c07d00f23b82571c6e90a6a11fc328843b01ee2b4a2a3c6dd0a8d2b5e335866f0be52b4e21d9345086d23c64788d210c322e22478c61711e12b3e30b861503c51d263a4857c8b2f082c8ec42e586a2165c1724ab588c64b82172cadd0c2a3fe458240e386a213d407182e509f22ad40f28afe956b075c1724ab18c2a4ee468a499b8d0e151436343258c2a3452172c0e309ea0d2417284f919d50b96192834901c60b9427c8ce286bf511c27642e585ca0d241a880e303b20d7c56742e586920d4417294450fae1e0c095910103b22ac238ac16b112d143e5dd8a8b02d62e9a286c7930fa64aba25ac1e515e5108e0958e6486bf13cc56240e389e2038a093caa10c2a2aa2071c35f01c6077c09382e501c60d7c1a8938f156a1ad42118ff915c5108e88087831062185495581df15ca31bc5694367983e185460a435f864a0d241728ab5024e13c49c78cc722021e043ea82f5255e475460b40e385ca2ad417a812709ea0c941a8834904e60d9c66f8acb133613c40b58cc9091e307488087790f021f848d987470faa3d242868341032212d422681bf06be038c38a436785ca2ad417a8127064a108c287816b06cd143e1728127156a44043c087d515ae13d4192835115e613c4570848f096a0ebc9b5442385ca049c55a91010ef246cc27a8351112e143c2118aa68a1f0b940938ab505ea0c941b3c3672581108e1728127156a44043bc91b305ea0d041aa8e490f021d1c3f08ad709ea1ad40c884f1191e108c7a4850f1cc6350a688c4050479323e1728127156a44043bc91b305ea0d041aa8e490fc213d41a886b509e227e467f86d5091e1a6ca204ad785ca2ad409384f5064a0d441a48ad719ce2bec6b4816b22021de48d9889718b12b5e30a82e5156a049c27a86b522021e0c41892ab15ae4ee468d4ad785ca049c55a91010ef246cc30a84f5064a0d4435a8ad7191e05ac6378d10991f39a47b54ad795ae31be31493e0956b13c427a812705ca2ad49c78c8e956b0b9409384f118de0d449c781df156931be27882e5024e0d2463747ab98da185463b474f9566185455e46578cae4c1a172c2e509ea0d341a4874f03ae2ef23a7c1d905cb0d341a884f515260d243d54127824e0d341a884f50e9e13c4172834903ca2eda093c74f069a0d4427a84f105ca0d2409387ab83ca2a2a172c2e517ad1d3e278834906a21eac09284f506a213c409581e515c11bbe377874f043139ee2a289948ecf15143b34267855e07bc1334e7788c6106273ac2cd06ed39ce13193089cd709b43074e6984c6486a3b3c16b0ecd32565d98ac3025a3252733d23b102320445688361153d39968ac92ae9cc714fc9354c6fa71e31ba5edd399024e04945ed4e4fa9362eca71dcba7239a2e5244bc3571e2520461ac8357155d1b5e86b92268dab2b7c9e58d068c4b2fc454a81df177d165e35a93b8864b0d2435d86b5064a15bc36a9350864b13c41a8834d06920c9440888970b2e0d5c1ac8aaf087a04b49c784f90c49165e1a4834d06a213c41b986bb0b2e1b5c27b83390282397236bc34906a22d6c44b881106920d341a884f1064a1aec0f282f517261d5c29f873902d21b5c5ccc7930efa1e24182815f29ad2e4e0eb8aa6912f20441a4834d06a213c4192837317262e945438359112e077c5cf4897950e2e6427b8141112d2e4e4088349069a0d4427883251c762e4c0eb8a9a9c7720441a4834d06a213c4192835706e6050471d84f71532225c5ed4e3b869a0d444088e3b03ae2a4a71dc1e510230d241a6835110222a2c71d8bc309ee07645de4e3b869a0d244088b95178a0d44278832517271a2c1b086bb22c21a9c29f88270e721e447a148978672049c7a6481186920d341a884f1064a128435d8811112e0d2435a84f927723302408c811153e4f2c60b48118d0a1a9c8e78827104a28d43c890d706c24734727913c864b1aec2cb832518fa30143458ba715620bcc7f984f918f50c9619288111512077c5d648118282204480b83731e9a2d6c0f287c0864b0dcc27b8339064a2e4c6048c1310224e3a192c32503ae2a22192c14105e6204478e8f4d064a0d7471d8cb4902304940958ab48eaf0d5c17b881126b91b5634d86d503861d5a72ecf4d02be3e5272ccadd1982077c68e48979ff2225a72bc269048a0b2c2a54e5584164db2728c6872195392e1d782a49c7b4a9c183499586b2458244bc4f509e20d441a683490d6a13e430a8e3d259a39344ca8e47112e392a2cbc4dd0b2e1ce24a4c9491a8d392e7258bf092934f2c583493392662522727c169227d393631593cc9c9707945df4e4986b216da723ccf11c8707946bf4e3d975e324455e93cb195938ee9608bb282fb05f42934e3986c2) (ReplayFast.packedGroup 6 0x7440f088310f521e440c380d301a2019c012895d06e2434c1a08e1f070205bc189873f1ca61ddc3b841eb8006132c27d814f1252048c1bc84cb09ea04a441387d10006057c8a641298d4e43543408a0281870354309848303e214dc41a806700d6000c0b184fb02be386485c933103e214dc73085930d79000e06a806d00d601a40018f7d03ca00ec0618451088a3e0c2c88f80818701ac0348067000638ac45480d503c200940f2803b09f6059478b83131ede00f403887130f9a120c2388f808007035409183790006030c0f2803b09ea13ec50189e721aa1a0c24688250fb24d3422884cc8187030c00180d502460de40f281e103a200ec22484f5056a0aa4501870121a9030e00180d502460de4036806900ce38dc0f2803b09ea13ec50189e721aa1a0c24688250fb21334228806900ce36540368e37000607c406a802703ca07840e8803b1cde0acc29b82b505520adc7168e331c5e39044d59192800701b40348067000638dc2ea8e3e800703540f2803b09f613d40e881e11152048c0368069004a0594001821b018600f40948f2106263dc2094c4f50475030e01d84fb09ea048c0f8818700d201c43858713234e1d443e681eb23ea04a406184b308a20f747d48a0b13ea158c7e144b3915201b4034802500323c8418981431ee20bfc92240c3807613d409180c300da01a400c82730152106c23d823b08e63ec210dc6810d4e20943ec916713ae0f742a884d083d7048c454806d00d2009400c85fd0baa3c840a182ff06263dc40f5821a847711441ee8fa9141627d4100c4832a2904a603680690ab5000e01d84fb1152048c06a86810d4e20c43d486a103e2061c0368069000604a4100823b0966156e75785d51d6912ce03c871910f60ad41c0423b80da01a47b885d51eed080645484fb025201c438591a703e2061c06a8069004a0c4c003825100f2023c78d82d110f504a64548069004a00f401c800706263aa2001c1f1007614dc27d812301aa1a0435388310f52209c3e887ff025217642ea823b000600f401f85c10402048c35088a900d201743928339202a278424684b2847700ec27d81f10a6e04a42ed84f50246035434086a7104a1f64038870923021fac32c887b001a2124425909904761234647855b0999196609180d50d021a9c41887a904030ad41548380825307c4454806d00d200946e78f2121720c4c0c98f711ed200f403d887b05520adc7c791931f6d048e06a882d11520de4422820101aa19644f5812902462514428806d00d601a4033805d02ca057c0f281e103a238dc715803b046e08e427a8a37140d080610088a8908b080452d46599152080406a81e5007613d45038659029e251232cc0d503ca00ec24189eb01aa079401d84f5140e123434681f10a6e19643e787d9099a20d629f932e8cb313d48a68a0683e307c427a84cb8076079406a41f19152132c0f88201112107c6265887506f2222c41a90d5104a07c4265887521aa209c3e88835229a21ba0f8c0d503a20784437848d0d1a2114036806b00d2019c02e8129024605940af8e371c5621741ee83db03e208e48b644cb83ae0352261c2f30d160d749ce883d107e1dec3c491df06550de6035806d11520de42fa861b01aa21341008a07116e299c4a2835d273a20fc3c4929f05ee25ea100c33504010de61bc85cb00da01ac2fa861b116e130c999932d0a7e1c1c47a44c380d601b42fa861b1416130c86d4379916e01ac03685f50c3603541bc8659191e132a32cc65901a90de6035806d0bea186c06a90d510621ea441287d90f0a1a0c2e580d301a201a403390db06f2252c0a7929f1c660c9c7d1865d099a1144469838093170bcc9f1498786a20a6a4a8c3511ff9246e035806704b5241636f945091eb01b4035933914c122a6454806900ce009400c88f50286387247ac8a911b313c427d81d28cb319644a548a981aa184c3748835259e009400c813f0a6e42e47bf48678dd20a6241ac0d5105b13ec309439b82720d3c8eb83338ce20c62100c4f90a02074a06ac0d5134e01ac036933881ab0ccc06a806b00ce097c171820100da01ac47a42019152080403680670bfa26849ba882c8667080406a806b00ce20d448d825d04160ccc2fe839b13410cce1aa8332906b186c41a862b04020dd44d9483581aa0804036806b00ce17f412f89a105c64dd4454882d8c32261a1cdc22b23ba2362199c06b00d24c02100c9ad0dc6035428088350d5d035606a89b30dba08044d086150c2e261c9dc88a8840303544d986dd0b464fc20ead2fd0cda430a06ac1d501aa14044d6867f09ea264428089ad0d4e209c3e8848300da019c27d898b091a080446c812b08060ebc25942018a6e1ba433d834f08ba3d7c4c393bf134103560ea803b066626b433f80d513221a9c4138791073615144cb853109422544100891a87370ccc4d6916112a20d8448d40d580761afc06a80d1098215241cd8583120a262c09c85491e4d0cce01d84f9105a0cca0eac86703aa264427a8e949d2f0ebc20141d59d2e1404241806d00ce26b427d840303aa262a74bc91b0076152419989ad1eaa0d844a84e9583b200ea643c60b0c220b1e16391229677321c30c8b3a9d270bdc17a8b9e8f3f1e7ca8b86c89d23072c95983729d1f1ac43244e7da85a39f45f34e3d8dd6192a4b5c96b025a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143c71d4a1798b617f462c40b385d6098412f80b3059638f21dec139069e0e6c18c83cd077a132a09ac5650c25009e09a8229043a009a09ac34f24c60c7409a84ca804f0d3c01384cb0631176617c85d887d30fa42be4a1388ee1932275c61714dd08c627585c50cde08c2507c6830d0a31224a5c94b0535282e30d886e940f307c0f28c58921324245c14a058cfe1b12501c179045927d63bc8785221927ae24f88310f52323c22a949513d306cc8d449e78d0a0bcc96249e1821a285a4ebc0d7284127361a88f5e937711dc32849b396264664368423d8a9608f431ec63d083126b6089813e9357026c21d41a980a201540d449a78a6e1bb488c422d845a087c01a49a1869e52da4cbccb70c322d0a4c8c3fb222925ee589864892c72a0430c8ada92bb070c73a494ba79e0a7a2c1d41321b50f0601a85930782170a206c40d0b0525165c586191a4524de30c8b1892572b6430c8a7e92532da430c8d0092472d2c30c8cbc84130824001491b891a2202487c47d0a72492c1e293b91d0e505c21f49098c323462481c6151a4d23f630a8d0a91eb185c5a648ed8c2e2e3a473c61716e5238616791ac91bb14ac35e48d99cd235a246bc4a111b9234e0198270919b0fec25f4527893614b40be810f0a4d231e35d932e91770314a2a48b78c521922454c4fb097e13c4296857a88ef11dc24380dc912340dc41e488b88921922428c13b10a1165637485950c91163e374858e90f719fc2a2911090eb1acc325486f859e192a42ec6171465215e30b8b508307043c0c14851826600d2426d1d9140a47da425c10f027d212617994188ec70d84a89854502d61d8a380c54505e6544c41c87011079211e1aa8938908b235c93f47b785d61eda41ac53f0ead20b6051853d034920a629f8a3a8fef0d8486b91b30fee44f23ffc14f12c51fde29f87f71e251fe60a7855311891fde0b483948fdf14cc87e47dd9ce61c5a3dbc6ed02351e7e17b867f25890f861b082f70cfe323c24f8827104a20c44f481b30f221e143d4845524720ca41f091f68c7714d414c46398c7218ec06e405d858a01720e9c6930c5638949ef81cb056618ac9478e2500ba0b140e9474985de44b22b4d359096e1d22159c5690565048e71286d1024601723b8c16b0fb91d6624892e48ea31d4420f841d1ddd1d4684284251de51cfe15390188e3344cc09089ca8e031dec2dd830283d70d440f546f7838e13b2361d4e50345196e0e181a28bb31d7c18d449d8aee1762001c0030939129e00184a68cb3000c6a946558006283a319c00319390f4e00183d28c27000c91a45fb80061fba110c0030441177600186f686d7000c1b545d980061e7a2e0c0032315164e0018f888b23000c3db455b800644ba2a8c0032a2d144e001863287ef000c1fb44eb8006381a268c00329c1132e00194c088eb000c23a44b3800651e21dfc003077d12ae001922a8933000c82644858006144a240c0031dd91126001904281bb000c06e4035800600d21bcc5ab276d0d962b190c280cf000c36e862b251e104c275806706be289c1368513225a28c21afc62b082613ac97e865b0cce0b1471240678006036c06480d900cd0cc631586dd24a61b4433486670a4628e41cc432185ea08ea18fc38104c60b3c7ef43138c564f7a159c003256a11fc36e856b0a2649ca150c66b0cde0be47128761073108ee2df85b9270908e6001928f0c561b74330866305c63894368839912ea193c0e582c52439086e00183510dba43a417192a51fbe198c330862b1c4a25d4136864f09021b420f8c5a90bf500b60b5802d220a3c4a0f5c0a30541074e00186dd242212149cd4123858a196c09190bc80bb431402e839883a3000c31586dd0c92151c9478e0b0c16410c3338e2482970b8c2a34129805e12aa091c66929b63a2c8c240c38a5e104c88d852480db000c25389bb006901ae339806980061d62033c415146101762d587ec807718ac9064027800604d4a614025821a056200cca5902b1000e0018019066e04a200cc00305d601ac033825f004e2514033806b04b6082c0128909003211ac036806911b227ac09593a10f021f543fd92af1446017401d831f03a612841af405d89ea4bc4503402780ce01ac12d80250032009c2418018804f082c23581d3063e00ec46c800300da01ac03486eb28f6009c29f932d09da4fc42fb848b00ba030a013c0270b15030e47091dd12510176491849f104e1f449ff84b111fa240c2fe80c2804f1fdc3fc87d110521a9c32a8685119a4ffc494401980320096001806b00ce0cc412f4019804e01b403380250032048c46686850d4e209c412882f0fa2435c3ec87fb11b223840a1814b00760c7c2818e970d0a211c001837d00da01a4033805d267e12bc476848b117613b4487853f227a1b0c2c5836514aa3e5c2ee414b80061bb434288d909ea2384473848d12e6053c42b948f0999048e013812311b224da091c02700d6019c24c40278246009c527412380da01ac033840304b60f1c11389cd0c32231a013c1230b5e000c0368067004e100c48d8393145104a650980028247000c1988a1281ab04ac8e740d382c6057c6c940d18a5a48ba061c06900ce057c0b28e3e8007132c27a837903d6280c06188a903e213ec09180d50252209c001815f0fa2275c957892b04720c84191814b02c6) (ReplayFast.packedGroup 6 0x22c29e80bf25f2190421d88d10102027c013803300620e84739822309a219144a8421d8a86361205fc2290116021c2088026811708a405f808b229219ac333894124c6087473941f1995633b41ab8c5e811702fc11481f1004e022c4a086710cde0eb41ff952283e3021400d80290182032c71492772a22140c29891c726560c72045c2290116140c25180bf006607c41d08e7283e316ac1d640bf817e181c4bc40bf8452021c013839f073619ec0f8926325ae02fc019839f0a061a54355822a85e30bc421c422b8c5e51741228645149d02fe33d86030452021c01381f125ae498c1158347077e1a7426080330c0e0e7c3178245017e191448f40bf8806012c129861b06e602fc18c8acf075241ec6c540bf86e6250c85490a321623bf419980be877f0e7c48641f18cd608a40438027073e0e6c01081f1100a12ec1df84011b8619141308311033d0efe0f888050452021c013839f068e0efc27c8403009618a431385310349189e1cd88050a7e101430d819f02420b2c18c83a9125226744358d748753436c47841f18cd608a40438027073e0e6c1d4802103e2370c322862709da12ea313caff062226020f8c66b0452021c013839f073607c425d45c78d161b1462b883e85e3189c1b08c0b18e107c63358229010e009c1cf83a9004200c4301861b068e13b40a48157018a02a457f81210622171c27c81f1080601bc17888f128661cdc18c90db250a289a39bc6a3105e1cdc0b341f18cd607c2161c2c31acd24a649486150c2e2d4a486c69725b1029e053829a91bb18a450f45d98cf6237221ec43d295a0d641ae8c088b2b098464e825c8a4f1c8c2fa44b3927a243218bd2a11cde12ca114c3170a024fec18b82290b2a08ac11483170b2a17644b084830dd20d1c1b988b70ca2094c29383191af1176627a83168b2b120c374867b0bb2298471e80730806097487d85950d7925866d7815a91eb348c6a5485186ea2672323d4330bfa1a9c41887a9070223d218bc34706e608a418b82230456250c2938253068e250c1b98401210619446bd8639959e2a02293c16d1c6e0c44a5843eb92c2204218bc229062e176453083eb1c79060e37981830af628da1f5c0730cde098412e82bd048a0fac33584bba292140a1f5c3eb277a0f9e3228402845313ec1144333a09e41ac13b8efc863324cc518891885970dcc52d424980d218a4a574229859608a418c824908020fe41ff83330d665172124c4f105f6056c70e42298596088c1a3837309e213fc115821d062212e4114807507f209241f3802314b50f9e42885270de6060c2bd8a370c7108a627884bb097a12e41658311026613fc10e8347019e214411482230cf60f9c201864704be1c8c35e86411c8118e633d88510b5618e4a57432f85c64f1a18ec0e506d63902067c3732542033a165c31705f20c7416582e3254a4f1c428841124950b2e18e84bb0cf60b2c2008e5285970c7425d831705f204ec8bc896f130a1c8c126864d05960cba4c2c31705f219ec12c94e9232639024b7c31705f20974130872305ba0cbe90d8244819f49dc06780cb0b0205b4197929912de49b44c244db89b61a7a739d4c90c1539be018852d082e05f2293c4170a4d39a68fe8d748c7318e42fa4d858822184269fc3ff04bd1bc620a86f09a7318646924d239a4634fca898d389af71acc8e2840107fe10fa6bcce7102c63e82161c2c31af215046b24d678586361269ad4330d4d0f9e1f383a7295d157e69a855f1af615046b34e618c2e35ca5bccb2916ce2de40168a7c9ca7191c13041f18c5207c23fcc36105ee1fe2199c333097d393672685d30baa424a726d0270ba240c2720c60d0c1e021c0344e3f8062008409f4e3da0420c722a9cd5f1ae6154c6c64e3b9b0e07645864e37862e0c6402a90f094c3298418e42b388fe0acc9974e33990215046424e2f959a05ac6704e2d9c9206248804e2b982e509454f86a3025a209c3e88c17229a306270fc2cb0da538666078615180d381e0ef8b6690ab02140408855053d223e4478485258e03721adc20b259505461ad81510655373e0c488969443524c51048678a56219a2c9c1370262164a6a9c669269d134688f84d12969348e61c8c3d1882266c61b40ed872203b268cc6dd25f1247e200891e94931b7414c4231949208c2680c6dd0c9d327615e8244971708ac2e448c782b6386c3798117118e0c6253fc1d714fd2e0e5908617183d05d636e8df882bb056c0ba815c88b30d3422c4a819502075c9d68ce689131ba4244489f8692527200ac44700290ef6078889e8117022c1de4b698dba3932392c07b1d1915660328724837306e42ac4655894219525a6c6850b9d051e2978146820706cc08140158366005244fc1b324e90f4e44f83d28ab7228c2ad4b13878a4fe2540cacd03ca2bea53fc1e51525299e0928aa894c3015c8104a5b9286420a259c85109660c72510ce8119891ebe35a829a852b0a5451043898b620e2239ec2f706890ee639e918c802f005c3d783b88d071a0c3428c4694b30f2c9b5444988921b42527c40104bd28de1b981cc84b7100412d4a318bfa0a7246ccfef11b128a62bc91ae929f185461a46c986a20274218429d853a253a289c6dd256e144c3644a0f8d02283a161c2c30a8a4e021dfc66f05f20bec1df85c2944f31942fe8c689447)) (q (ReplayFast.packedGroup 6 0x5860b08006821727c4085432b8e963cea18ec36b0c1908764ce894480d301a410e8034848339040428069048200d2124c3fd23f102960528e728373225c19990d28217042c0dc80270c5619ec40582178c56075433383990c161b7431585470c9253a4019872e8373009c94783470a5a0cc42ba85730c26151a085c0270d4219ec08581b90a06048e36e862b0d362da409141d58dba18ac09141b982160d1c0138d19150207541af928f1bbe06e4507861714e22cdc9bf8b3483ab0d7c0ea81b90c2e2d245908a73168e1dc45a241d586be185c0ea8b2903b229ba0eac61706ae07945bc41b98c564a3c36e85771452184c8d0410b804e033e3158a1e8187158c1b280c31aa500b61288546804f27c401693fb004d00b61a38943004e001419a867b005a033c085834d10ca11740c181d72695060e0eb8b048217009c33d89a1005a0014067833503ae2a0c30b8b04819f00b401386e910ca033c4bc863b04c6042c1d6887f03ae2b0a085c10b03ae049a085d3712472075c3a740cf804e219401680cf0216075c30b8a848217075c58340cf804e219401680cf0216075c275410b83ae2aa2067c027005a219446e80cf2866161c17b818326e2085c78981d712560f8495585fd0b3a209c95d8839111a536422a810b0371060e4149160819f033c0eb8abf0bfa20e429f8a3b0c2a2aca067c1d7157900b601393fb005a0d1c0028335049100b6013834710ca033c6798c7d184a2b4442b886708b233940168cd0819f0d1c01386e9019e25e431d82630739033e1a38b83068e009c43280cf26e2085c78981d50306185c5394183868e009c067886526e23c4c0b5821703aa05a491c82630306185c4098b4683ab05a466b85611c5d053630d8a1e819f31dc30b8b30804f001419a8347004e088c1718979019e098c0a6891903aa07940f841d583e224cc0ea8b5b12a20e820ead145104e1e441cd80a303b220420a6c02712f2098c1398005066a0d1c0ea831d1b0e32a462e8a3d19d6290434590d305ee45043c987970f12210ca96832b227a4e7415b814d08aa46a218ec1d5004e25e41318347063a0d0c655887f18bd0d0e1a3802712f2098c0ea831d04e6458486d914508aa209c41887910f520e0407782ad05ae1dbc1d4887f068624d473f43a9981a25a44b689ea863b33b463a8c1d0cfe3d7491c41d5800a0cd418e802712f2098c1a381e519e2308c67c8c7b0d1648e43cb88432a261b1c3628ce30a7e186c0ea861519810c76013897904c60d1c18e81e507510eb64a78c6487530e7467983a18c2a330a1ced145104e1e441cdc36724721eaa18ec26303ca0c740be8c7d184a3efc19f431da2c2436c8a2853f0a8a186c41381d50f2231cc91c8c1a83e307c43e08906863718a4132c5a92885009e0138347063609940f2822a8637248c0f289088457185430b8b58845314f41154027868e001419a80271c8e08a40f28617170908ae20983cf0ca9009e1a38943063600141a3802704560c72199c26302d2204a18ec47d28661a9c41887a9063a0e04167864d0c36436c30b81e5170d0c76a1986a7104a435c30b8b5116922c848b090db2a2614fc30d81d5168d0c6e0028347004e08aca198a0708fa1a9c41290d7063607740f28d808637339c679916121b6544c29f861b03aa3382115c335243618a42d48723288611f456b950923f208aa013c347004e2a040c1c6170c2a09940eb8a74804f0d1c002833503062a0430b802683070d1c0c1894308fa50cc1b98a810d4e20c430b87a916b6436c8b0861b0c9a0b3c3238381216216245a44183868e486c8e886290b523e349f08723081e104ca21847d28de1ad456b950923f203740c1831a862b17bc68942658c2a185c5a0424f88fa0f144e94249845233c2115c24f0a0508a630b8b4e82fb31f417b8c24827714fc30d81d4826710f417887031231033e1a682a2814b00bc0be409383ae33c2013ca8303ae2d3a002c09307fe00141a3802706e652c2013c027069a0d1c4f889428127009c1a786b5069a1aec115809308fa468421f82ed238a47a4052801f0b29024e013834f068e0d340028b8b1286024c24184f5118e0dcc72e4093928618e463c4005804e0d3c0028315045608a425e8005804e0c54115834706e60d341a7867b0b92033c3af81330b0e14048d68a1f09061654a07824d29d2186c03984f507f20b54425869f135a180c0028943012623c483f90db20f61d446934093a146402c8588efd209e012407392b9012504ce013834f019e1d7c18a85c904560d1c1b9834d0d7616548e28401087e250c31c9082819f13ec013813b069a0c5409985c9061e08ac1a3867b09e2033c13284ff12860922132c6b508021922124c4f106e612e412480232105033e067826104ba01a413486111c823a1c1f3422b804e1ad41a68629243622dc391936684531d7c1ff8594817f02fc1b0835d18d902fe60383591829009e1148861004d022e1dd841108f62342013c2290116009ca88853d0639022e045822928de00840188033100616ac3058e41082e02fc4a0822305c609b4132824504b102fe054827129d2035c43a90dd0349022e114808b017e08ac29e9511004e0e7497c8641086d08ae114822b004e0c7642d84b2845708a404580bf00660e9c87d8e7304460b8c12c40bf810e0e8c013408b8452) (ReplayFast.packedGroup 6 0x1dec30b8b6d150a2c742ef8b2e87c31a841a38617067205041f043bb955e0eec620440d8a5e104c89886650cc6148473692fd038a18bc1b5847513550be65448a8715222a5c54782f705f10bbe30b82ee8793185c59742df83760b7c13784a6814302841e4927c879f104c24d84f1078a384c45681c508190e365378b29164a21145934347a8f60a8216fd2fd2186186c8b442a1800a07cc1058615068e0b7c15091dd0ad50d1e16f8615068e0b7c1c68685109207ca1c6c2df0c2a07cc49f820b18621a0421f91b085431854150838d0bfa14b21c6c2a105be18541a3c1f30bfa082c8ee893f18610a8630a838d05be07cc10591ab068e1224618921b0542098c1e7448983e6082c3b6843f85ea301a1c6c93f05be18540f9820b235607cc1058c31068e4aac22c88270aa217e216fc2df27f612220f9c00503e63e6c1c68ad9179e2d3461741f3800a07cc30c843f0ae63e6c1c686830b561a9c413877b0f2216142c991331b9e16522e0cc471eaa31622d5c68315f62aa45768abd21aa21fc1ab88251062079c3c287a92a5a463c1c0459583be32922c9c1df17e116160ef8c588ae707cc0eb8572887f07cc0eb838d1f362aa424f88310f52209c3c88aa91256038c21f4573871a3e6c9fd892a887f4b2c55e41f3800a3e6c0f9838d177e2b345a68c1e877304b418485bf228d0e360f9843f0c2a0e3401185fd077215cc2c28ddf1a36077c56d458583ca347a2b9ccc31bbe32fa1dcc5fd03e60014350856b07720d742b982f30c2e078c17184d1046a44342bbc7870ef616ec9ea4573979a2f447aa831b17910ee62fe8cbb197e0c6c65c80bf1ea90e3621f8615000a185c1c685730772185c2a382e30456077c53a457383e62d040a58cc280bb2da402e456b985a30540ef8aa08ac72e545cf81df150d0ee60f983b88aa32a840968c26887f07cc21f85fd0c2a14b629688dd019e349a296c5fd11ba001465f8bd118624fec50f81e30c3608441f24513800a033c600443f83e600141c68615019e0ee65ea8c3519862b7c646868505e60d5c40f818922a90eb63368522846f08dc8c3438d83e61afc1b980050d420ce430a80bf21050c7606b82c5063907ce10b81f286df2fc457d8ea718b107ce0f9893f077107ce4448f9b03e600141b781d912550dbe57d8bf1169a31621b2c005127e30020f9c1f30bfa18541b2893f15b62d346184365800a24fc5e841f386de07cc30a8adf169a30d20f9d1e7104a435c1b781f30c2e18541d6871b05d61bac002888906fa0e3421c836515a90e3633f838d2a3232121d6c67f0a590dbe0f980051112269400291e7104a185424490d70dd60bac5e6871b087d0b7e30a8bcd03b22a320f9c0051f360b7c1b7920d0c520ee456792cd03e64e3c61d436f85be00147cd836f259a07cc1d68c3a86df3e6c28988af04c6185436a91e7104e1e441b742df800a22247cd920d0c520ee416f854397e2076454a452d8c2a291453a451392ce0eb449444898c2e185458843b985c20d249bc83b9053511e6315928d26e6122423c855112711436314952a856714d41594231845e08c2275c6eb0e91139e00285ea89a3001494144bb89e2243a25cc005243d020e0788e8280db020c03644a3825a14321d0c1ad09cd0dbe9fb83a1184d0bbe5978a850b9e2c7216fc615068e185c5888b4d14e9082625f805b0411085e37081d10a8e18ac17382df05de19242e0836f0da6494c3308575042d116633c87ee887f2f2c21cd23d27b621ea041c083010e149218ac3150c2e521221ac34b25ed10c65ef8bb903be2a3a208c5a30c222ad42a543e9946a2f121f3c66d0b26475a1f0c8e51ea10f3e60a8b97180e4e5c61a43bf8a62541a1ddc12d075b4a749c686a28743341c91c8c7e873b18ac2a5436598562d345e5434f95be1864542434d8c461cca1a3c6150c2e2c8a19acb2b06671864617432f8a56148a18bc0eb1c4508f636e863104790c46062942a852b014414a423d8d324acca2186d30be2072c1f4405d8c561b7434d86cd047a0174368430f8d0a0bdc94042db818e0b6c162894b053e10d432742fb9832173460242f98922518a124c9390c560db41b7847726e5009e23d872e800b009c124800485431b7c31b9309257e241413683ac84930d1c3c686dd0c623a441fe8370800b009c00282238c56202a053c6dd1cbd001619a8005014e0d3c19a867b0dba4bdc0a582a10492498a053c335014e0012085c9551b19029e19a867b02160bec1118941106e19bc17c80a709e24a4434d8e3f18de1652053c2fb069a0cd44a0866f0446029c136834702161a6c11e42c98592144a17dc10b0cf6048a11ec6dd0c560ccc712413f8c22182c31f91f882170d9411e82fb021604fc0278311061e10c2188c2a106c908f61b28335106e0a82085c36505f60be4338833502160c5c1a682a08217517c1b28335047a0c44187832f047a042c1b283111f3623c211ec10b06ca0be43358335106e0e7447883a104790d96a2f810b066a25041dd424983aa09241df433586ca0cd21e1c245136e387a1dfc66707310cd619a810b077727c447843ad8ad60dc21d4c62b1a010e861e18b8a873b09c43b080d701b618fc2c286d88737183430785ab0831042e0858365804e292431582e310e90d0e7198c82814f029c308860d004218f2199d0750da1))) (q (q (ReplayFast.packedGroup 6 0x1c3a582811e8d083609b83cd23ad05464488e308137038c04d840c825305ac25185b6814334a41d88d4c80e709bc036405b813a089403983cd026e016a045c47d011600dc1718fdf296a181c326408b88fa00dc2d780a10dd2022c2fe858f014e22dc30d92970a7e1c1c5138b8f27ca144a045c0a1000a035401b86a106724ad43748587000a106c2d78223143e022c46e823f09f646b4317862d1be6426c17680dd252e13d42b281c5039607248cc869f01e204a47f090831f424244239900500f6042414e892705e201843e483db041a084c37a40a1800a035435085af045205442fe9509014e13c4050833904ca16a490d8629042a47e439183f904b909962bd837306320b0c84041518452001406a86a1044613c4050924b0d520ce42bd8405104e209484f87e30fb2185c0a8940b249a077459442298d420994a8480050a0600dc06a86a10b5e088c2fe8023063608a414b831928661a9c41887a9104a435c413877b11ea0e04167864d0c36436c513946718010a5e2fe80d5184222c45e0426581aa1a8400283390b5e088c165417d8ef61e440be423f8a7a027c9bb4129846604a425c4239850e09720fec1fd0069035600280d4842f1bac1e290e480db14c40bc806c82a32ddc5c38b2f289e2e0206ad47b02a217f401b8239042e1bac6fc952b0c3618a4a19893906aa436c1b28d4b01aa32ca11cd47b159e054210ac5270c1906e6086945a82a351ec0a8417da202290c2db4151842e054433c84c7006d054601b817d2a56186c0a8835506ea269430a93f71a0d05f601b920d0c3605441aa885082a30bac40641338dd60d242064037800a00da083cedb0bb63c12050c4fb079d00de0508107116200da083c037068e17f408382a104460a841a385fd0b5e04cc0be84130372054410a831b0472077c62f81f1189e3a24622423983be303210ac6a1063231a46088c530ece285a0a8c8dd09f605420dccc051842306c46e831b02d630747b08c1882fb17f48e8924b02a34f2c61e4133953e2a745578aab0c5216a446e92fd154e39ec55240a18542088c1508347006e17f408380a10b5e04cc2fe847d02a205f40dc86292436099432682631cfa0b3c8a092fb176506e6350831918022fac5d8876717e505f65e28ba7177a1d8c5dd41518bfa287c46e861b1802323c5e041338bfa104c23e91d1180207745e04107974623742b140a195162a245438a9704460c6c1ab88dd15362a3c7aa8a9280a7098c97f403785420d1c02980670dba18ac01b823904e60acc0be8569141e028409986a5104e1dec14b81b905e644cc8d58215041e077c35288250f0a27ec413879102a216d440e81070922125c55b88770df6434ca96920b04cd054655c8ae921a6225ca96815104ce041411f41b98542019c2b48a0f0c561b7409986a5104a077c54e8aa3154a2aac24881b8852f0d1c1508067056608e40be8569141e18ac36e81330d4a20bc3fd88270fc61dec14b853905ae0bcc8d585b5103a0b8c8a5927308d610a42c5853f1c150b5e60d82fb153d04ce5078347294204cc3529155104e20943c882d705b6373c64f8c970eb2329a16dcaf315fa1d6457542d7981a316ca1181b98b3a2202099cc75183a2b2c66f8ce919aa05ac2ce84910cbe44843f3853f0a22101470540a1868e014c1508067006e0acc11c817d0ad2283c05081330d4a209c0ef82f882fb1b7431580e30d9a28a498982db06e104ce5dd8b950a1e2e9c3428f610d4a2ee441386cd0f22229a050cbe7173e2a4c5de8bad0d0a05ac3529125112d014e1a38037071a014c05081b9026605f40ef834710222abc56186852356079ca01906910fd05f66128ad102fa4af2099cc5f03e22c0465581331add06e613981b903ca479c41290d7068e07644088ac92a262a7a0dcd1e710621ea4413877b068e07c4a50883906ea0c0c22a81b9070203bc15681b320d20b5c9cb876f12da25a43fe41b998ea30745658cdf026705ac40f40a1a37e1a9441290d7104e1e44177813301422fbc5d98a9b0e2a2e92050c1df014104ce5f381f1173e2a4c4758bac8143204454395131521014e1c682a1079e0d1c350838d0542104c8e894330d4a209c3e88791006e14bc3f88053013611f40509113075e04cc0dc83bb05be20e433693c483731a8409983c917662f140dc8ba4879310c441c892f0a922f5a04dc4130a5e1fc425092d124aa430c0e283c90876026c2c8836b1cd50f263208e6b08e9014e1c682a1006e14bc3f8805287770f241dd9323037232521e4ccd107d2453466e413ba73a04ec9ae4053881a104c297847d00a50e36150803706031ba49dc42978d4a2094413834714420a5c71591ab0b7e16d418042ef94462f1214bcccd25ca305a148d2b508fe1ba429a8413081a014e889843b00a6026c14b82910c9e204c2fd817b06d500de150822307920bbc15080370a720d1c1e483e10d4a209c3f1877b104a185c1c6843f078a492c8a58405091246ac17985b50dfd12265949009164d10fe2448a6c871b126c861853f124e20e201bc3c9087e0d1c1e483e10d4a209c3f187d10ef60a842d78617006e0e3429684890bbe381c5a1452d94e629f453d8a6d06ba1c02244cb0f03be2c5a01bc47d0a5e104c56980c51286537c01b43c98cfe1a141e443e187c20a841a386e906a6348221fc6a5104e) (ReplayFast.packedGroup 6 0x9848d68d828187082c0614295811a33d41ac8381109a1e9410587910e2e030e131827d171a030c69286150529030e0f580c284c3023467a91f703be2c2414b94a304160a0c5c6835104c2349430a8f9b1b110a5e0468cf523ee0b3c17f826304f22e341a882610536165c692808d19ea0d645ff87790ef646cc3d2871723ee09e430a8b8d052b3fe46c4429384f208945c64261a3ee0b3c416895102d23952112c225011a33d4658835718cd089613086e91962089429b87b110ca27345ff8d8905c6352498791010ef246cc38b82631fbe4dba112c261044a3522130c6790f62030a112cb09000a2ffc658812d2a3a1de43c091b30faa16dc0b4816b1aee15848a68d628187023467a81d716110236658808d1ff2090c0618d77011a08943758df91a92515c6334225818635dc63382f7161205ac1128d49091e09846c7868b06c247343c987950f2e201c3f388430b363d2420288b90c1509865848293011a0b9c23c4225818635dc0468d890692319c22c8d830ec6363c3708d2126dd030e0468d8914be04cc9b7408d971a090404682951a4a02961e89114811b090c6a48c67011a262c6b1408da3ca362414e82251a922e3469c829d011a360c6338a5f04c2363c34580a51aee030c2a29079107e101414b40a58b4614bc20984a10149098624e862b09d502365c68241171a32c469c829d011a358c002826117fd030e24782f30efa1f4ca3b8307271253f2046c08d1aee00145ff829d1612319c0928ea70f021f5427792af1a9102360028bff053a2c245c68c670186158419e808c818732c40028bff053a2e346338d6316123a9c3bc87810f0a1f54529897306c235246c7849b018622ac046cd2502d20232152c677134d0a765c68d390a7a2e34a838240852b18645c6429383b2360a130cb0904c20ebc1e882a51a91098658485c9031a082c6bb91d902d612443bc937d0fc2098c6888510848700145ff42418c2e362211cc919011624ca116c68f0d0e31aa110c5491bce38c208fc66d0cde047a109c4bd1ad908364968346816302c420141ff84260caa0fbc01f22a5073635080d50671072602a85c4833f44d4880417b8d160ca4a54913c82a31f443bd83b882730cdc4bb40ad8f061e5c716405993220eac02c8419222a3e6c2318411050e193202cc99102a2193430185c50c5201640fb8e5680b304e44c8815122ba19341d586510dc6180c2e18629010e02b402c83391a7d01662e285c300b2194437186b30442177426d8522826b18645ea40ad9322054432683ab0272180c09a8805010e067c0bc817b06d617149b48075015a04020cfc22d0b8905461758f9b02a204d409c88050756021c501819e83572cf430c8c8a833f0b8c7cd81510a2e0a1c33b800506a6464c2a5416d8a92292a0a8c5a30b8a168c1d5808702a21ad435d816d035505464c88677033e464c37e815082ab226c59641519322067c32183ab08c622dc933867725ee04d40b6861b0b860ebc14a82cf0272021c9b4822d0c2609440e6810d02aa0fac93881c9158e2b145688151159507261c087a312c61b5c1a741ab8a4612a4116419f8b4653aa0b6c2eb0a3a14547cd89911ebe19243018293010e04e409a85c3073e00140ff857103920ebc30d829504160d4c116825304a2067c0908131035605b20ffc461010e184a09ac991010e1ba4328864908c6180c2e185c525c2016409a852b0a3a4cba09ac135065e087c25341fb83f628020f8c2870c9506ae178843d03e205449948e4f178904e636e92530c56118488a86490c964b842ba855a8007000c01185a9243647443148ddf027221e42f881ff074606ac045840a8357126c106803500da0fc409888a8827318a435080d5243606ac09c813702620ce4121824103fe08e2121c67d000618a450f80231bbe1a8406a81ab0272022c19c81210d3a474490d853b21d617d4391835105c61934200826104160a3c0d2816901aa1a9c41290d701164e1c30a858d1cfa2e5c05f913c835719a48eb862924360fc40d585f480070354002862924361a8400181ab0bea4d9c1f9864d050e53ea0d5c72305c60fec32640038b5203946ef83730636313446e800523a21014314921b0d420ce484190a103e20bc415c93b5047207fc121872305c6193450990670d9206ac1fa90890c52428418d88dd0b52039429d800302621bcc1208fa1080212dc0a78e7105f624c418b42398c52486c2fa936707f208e432641f9871a23646b0411592f6100a02ac3c103f20eec02a8051022907e688a83fb03f20a1c14e864c845708ac48443c183f209c41438408877707e40028232866318ac36e928f03a2151c05380ff08ae0eec19883990cce11247124331857612ac2ba83310a6247e40f943bb83a2029c22b85470c561cbc1cd803329d104fe209903d027d0e96421880e81e703cc8c8872104e6106c025438d91b239a21b2c42b0d790d1e1d289b286334b5c20c42fb88aa114c84742f987fe000a177c469248d0b7e017801d04650b6e813845120590b5e0118081010a415c782827b20210abe0f782af13a10b2e1a88a3e85870f2c1f385c2856719d436d90e8827f168c2e48413027d08fe23b823e8543501ca8583c0853b181430394d0852f488486342658a7e05e473e423f86d61922114c84323b508966a4812d161108561a8944c8427)) (q (ReplayFast.packedGroup 6 0x40bc000841b015209cc01a82532462005c7fa901907620ecc0f686ee806b407c12c80f3051e1cfa00bc25324623fd480c80490b7a07b400b402580f6407c12c80f305560a9c811831f20310066087813d0286061c0c984ad1da2005621283b48027004c0088e5b002a100481540159ea6130497583ff0f86409c812902d1c4e466c3e4935e8027004472d801307fe409420083f92056409c3da902d002a00641fc902700ca1004815844501e200bc1ff90251f923d040828189035a40b42c480451da200942d89022804b01ec900917b203e406415d828b04e100661ff9025240e40b420083f92056409c0ad801581e21304713919b0f92205a009c10d0022396c0028f2909e2056a008c06f02ca26f47a0810d23d60044037808302ca3d044de8015000a032c086821302b6409416d9027021a376426084d709c6004c768804f00d50056037808305b6409c0b28f41137a04340748159098200141099025007e1dac800401180223b44037808302ca3d044de810d053a539437991eb0196130481382db1f9240b4009902500ae12f40a184cb071e0e7c1ef90290f6614247044013872203841ef40118cde19ac0378083205a06cc0b28f41137a0434074805f1bb2013c14e81c703823f2437991eb002213c44d6401185b6409c260807b2046013c0408dd9030e06740cd8011040a00d41c783df2336467c15582b9203e464c8184011a04e40648bd8a2d0026466c1ef400180ea006481680fd2056162422380df00f205fc23687c70f8a1f2c8d3874d00220ef40488001008600e40818ff51cb6094c80f82d1012900460128f41002203140c3818b0029009607e902b003240b42c4844701be01040c78045204a0094a3a8090804b004407e902b0192106c20f92e12051004601280891f9200440c58ed080230064008867101120e542948fc9004a061c06081891e8204440278145082e132a044c025030e00440628386804b040476880fd2056006481684470022037c0628589004a3de4022902502be0602022c42528ea39e2012c11702ad006600c80450022031407a8ed101120092022c019030e0096012902501fa40ac06f80fb01ea407c76884251cf2011438e871f0eee1f3440d903106f6485c8114025804a0ffc72d408983160e1c7e4402580de006601280110cde19ac0628dd9003226f2022c0110cd619c40638dd904e609dc0d8402581da009426c9026804b022481280f51da2011407e902b084a130471387b30f7a469c01240ed8982022481280fd2056396c26c9027007e03b20d8d123203102261ff80891cb506067a080050222084a0bfc0fd084e40aa012c0f51da24cdc7a080df018a02440c081870316141400ac17f1f91004600a80fd2056037c012902700ca11140808ed105460a848128425008a06c4811902f102a1f243e3919b0f7a469c713801103021304726850509d106c607d901f00f203f481580df055606c439042a187fe0a8a0c0c0df018a4cdc04887df05f5040600a80f50105022626e81631ef1020e1788e5a804b009403ac1811da1009600a83f1204a136407e902b01be109403a901f01f6396c01290e12062020c74388bf2051020e81280fd20561094044801501be37643b480832052110c23685870c6e22ea012c7c7234e009415040838a323a2c877831080eb03f404482cf07f2040200ac01501fa40ac2c4902c802b40b403a902703023b4403c806501fa40ac041801501fa40ac22383171cb603ec80f82a720320c1c3e487c723361ef43039029072e107c3cd872d080e13247e48505030a3de218bc06f0547031414e4015a0620c5c80f80fb1cb6019407e902b018a0cac9af87c90f8a0cbc3f5861f002a26f40b284c105450cbe062919b07c6383c2608f7902ca0a8a195c07901fa020c815431780f2019407e902b055a020a0c0c0f701ea097a03ad02d00ea060481483171da203dc1954317a05a01d40c09029062e396c07d832ba03e0ab415390310c0e406218bc0fd2056111c18387c90e1a3852012c06f018a00920c0c0fd2056111c06283170f921f1c38687bd234e060480f80f701f63b4420f93371e8200964de84e10049060607e902b05560a9c811832b1da206048128e1507e6396a0c0d3471cf21414284818703023f22195d01901fa40ac07a8e5b14123fd418fc28f195d0c5e07e902b01be11b420f8ed101ee27bc80f407581fa40ac816844700ea3b4407a83071cb6017c07e902b088e037c3e28e7f137a4bac7e4430781fa40ac06f847080eb01e407e902b205a111c183807502050c1e07e902b01be1f14236842507e2409203ac05f00ea396a17dcf412052061c0c58fc9021e20aa07ec0fd01fe097a178c9bd02ca13744f08f40854700947a042a1a66e3d0214ece5b137a05943ad8f408537371435e42979f22282c1f242958cee438a0d3c1a704c64e9a149c00517b102761ab80c280e70d44151829b013a01ca130c20b1f3506ee0c685a3037609bc90483d5094d090e247812d242509064fc8411222902360468cb0844b0b3c13189868187272c09091010ef21dec8d987a5063e1c5a046c0c3011a33d411281e51b05030e5c68241171a34e40618d8f14be0a8401783fd04e20e72061c243011a33d414a80c323b2528c3bd87a504c20a4c6c140c3852a0b3c0468cf506b2030c38b87910f4a) (q (ReplayFast.packedGroup 6 0x33ec6858c29000a377c5e48d0f0f3e3202036d0d5104a435c41387d10ef6022c03685b90b76442c8ec8005178d01b604585fd0046301c06f8c892822377c64640538c2a001402e808b0c2e1aa4413882510621e143d4806d017e00d45cd8b97175206dc43f805317a102fe02e80bf01161aa441387d10b5e309c6148e190642442a05fc05d01161aa441388250f0a20c43d481a9006e0d443e887910ef60bcc9ea820b259631fc05f8c808353022c30b8b5916462ccc342887f036e2024a9640bf8476442a036c08b0d52209c41887a90c2e209486b81a9006e0d443c8877b011603540dd80bf06ea20e41c0861b0a7e03bc167895b00da0d0c73e8fff20d24e5a0ddcc3517aa32341ad93d483532d845ac8b2328222d5202ec61501aa017404581a9198630542788cb718da1e7c0028bb4835313c40dd805d0116185c18d9433035230d469392ab104e209441887850f5232340dbc79106ae54b486981e7046e0e020d4c0370116074c0d48d03184e17f4955835d104e20e43c8853f0a8a33f429887391e8631fa0d4c08b006e03548a28827104a1f8c86b81a91862248449285fd03c630ac91e927f10f6266c30f81b70f39078e8a288310f5202fc603837522c247dc30d853f059e256c03641a9991e186c4ad9145104a435c9ae854f0a7e20bc3fd8a5506ba544c41887a9011600dc0f39495059e0ab403689c1137e4642036c3510a6201cc0d4806c83a72d840f18b2323ce0d7441391610f2214fc2a28b570a621ce47a18b32837701740458d1f0636022c616835d0c2e270c4e28d1b0bfa4aac41c83751062115430f87a913d20e0202ec0d5011601720b8c117297d02ce77a81710165039e00280e6818f031c06289ba836b18546b941b1806616b4137819c834f1bac6fc419d8c1a39dc308418f8b4a53d20c6c0c9031736f435e4189a8a604243394181a20244cc58f417f822e12920aecb0b025a352a0acc6e32781051e59580d5165905160028338827f543c0dd413d9ff25002099c77d01c104569468132819b033418e41118402074a055c0f90155042608b815a820f06d48a8410383863f72080c351111d03f63ff865d28fd03ee3c887dc811302247cd403581e62fd402b80351ff203545f840f380ae04e401a405781e6015c5f98629006a05cc5f8808b07ae2fd2079cbcd006a015c5f9817301e5013627c804d0ee9015e01a814b17ee2ef406f8057173e4e7441f8789107a1e44869868f006a09cc00c952d01de08da02bc0df1d262ef45cf8bf706ba1a3c02b803511e623dc30e861f0ba605ec139952d0f1206cc3d391a923ed015e2e58bbd006a09cc479805717ee1a1c07d8bf52746209c41288310f22435c3c287a9173e4e749ae861d01be47dc869952d036603bc15740fb80ae13fc27c8bdf006a2fdc5de8025091a03ec1a8944d1cfa51fc5cf40fb94fe2ef202bc12f00ad03ce30a8bf080af00d402b8bcd0c2a3fe45f8405797ea00d402b950f01162fc202bcbf5006a00dc5f885a30c560e7402b81010512182c146857f0b9100d60798bf50dc613e409780fd01f60bac01a40fb977a29fc5fb8bdf173e053c5de8103162e23e413283f701f5040e5cf835d118a3a4c06f40fd81e62fd407ac6290d2a1b8c9e8888481e72c5c07d80f5007603ca02bc05710660ebc1e88bdf0e060092079c0fd01ea2c5c1a980f3020319dc36e862b073a4c448638365085e0ea414385c881fb03d458b861717e20e7402a8f9a81eb2c5c07d80f5222903ee30b8bf081eb2c5c07983af17ee19fc1e880f522ca4e4a07ac41328023e6a079c6191799034624d80d124fa051c0c988ac81db19dc2d181c9086a090204bc097113e04840b489b081cf4fb41bc40df81be3e6c1138b390c3227e464240e1a7923e6a06fcca5048e037ca3d8c750dc600145d68c0d025e32ac0708b3904220a5a070c6e30cea43a40eb8aba81bf022c654404d8dc60f1c9c8847d0099032e0838f10808b039c02240c997b600dc96640c1a82a513a054c5b10715029e053844d08aa42da053d0b5089e42fa04ac687216502462d1884f235a168c4518091143e170c2418059156a14ac99782ed090102462d18f9b050e1842044c1f10a95020ea7688b280eb2cf45c88359169d01ae379815c80c305a490c4057827e0632027c0a703a215fc88a404d8ca2094c2e1945d074e0452024cbe109160ebc19e8e6317e1010629e83510146069c0f54039806600841194025807200940208cc8804b30e401281d715c1010e17188b2804b009469684f90071009601286e30071009601c84c1004a2d9c1a8800517ae0bcc33a814f0086350c1ae88c525ee34aa021c12f00710106012813916cd00e601c8d3d004a3fe45b340399a82022c30a8cfe806b0cdc1ec80b2804b185c69e85a30c32213c67f401986ba42ca00bd4e51c36514c29140158d0208b2009c07f08861074876401185e627d489940018022396c0098f7902be3d041fc83ff009a1004813902520560e44222800501e200647e4810900023b440c58425008a39e400a83a1002e162438f886b203e1f34532400180263de40af8f410022396c02683ff204a100481583f9204e0e4400280f100323f24084807b088a06bc0308001004a005e0088e5b07fe4094200902b07f2409c1c880f1205e11141298ff5076e1eb43e4846e8003) (ReplayFast.packedGroup 6 0x1a1c07a82e8800f0c4c3498e25016e002c00380990d9e01f403d8fd9013e183403d807d0b520ba47438fcf0ba233da04fc0991c1a50c436d867500ee15bc306839b0b5a14f435e809f00d2066c26e811e813350c4349867500f601e439186090c0e44a40e590bd09323a2c28c80990afa3ae476484e527624d6c7604007816e1a4c0058675000e181c9ef91290a3642f2003c0b701ce01e403e80bb0a3a061415f8eab021e057c00340bba7564d940e18370816f1b6c0058675016e02ec081800b00f601fc03e8fd1058a21cc03f807b00fa3f4400581030ec2081c10287231f9a18dc17486db0d2619d403d807f041a3fa42ea8ff082071a4c71240e78db619d405dc19703321af205bc6930cea01fc03c807d1dc61c9405b93ab2252146c3028c86816f01e403f807d1dc628e4392400b8cea01fc03c807d045a085407381151dc61c9400593ab27be538c081811d1c2d002e0e9822d022a1c9403c807f00fa3b8c0058ef9299618ca005c07f022a01e411681611e1a085439281851d62039c784800b017602dc05c81c50d8213044da898306ae0d340a9416189f208b403c807f022a1c944ae8ef9042a061475880e71e1208c42648eff0e4a01e403f8351208e0fe40ca81611c21074e10a822d022a039c1a89383289601e403f807d1dc6036c39280d921ba04747ee81851d623c2433a93a91df2074c23386051dfe19cc26486970461074e03f80791e123c3486386c114ae18544ea411581ce0854116867500f207c406d80d92862118c22f8377046e08cc0c28fdd0a3e103c304867303a61a5411d82e904d2091c08a41f181ce0854116867503e2383411b82590d260acc9d58103063109661a88e0d00f201f44ae8edf289601f403c8e0d030a3aac77290eb03a62b942648230846f08b470680e706a24f7c11b91fb053d08de03c822d00fa3ba407393df1dca383410a83511dbe0714a2581d28467039c9ef822d00f601e47628ec91d7e1b044da898306ae25320f8c60703e20d44a2541f181ce4f7c10a822d21d610640188233030a538c0e9823b048e07c411b899e83e307c43fa858b08d64f4a123c23100f2071478384c91d6d08ee03c8efb1dee3ab426489fd141a15144fb423381ce4f7c10a822d00f601e47628ec909f207141b98ebe838b1b041188a470a8228aa073c215045a01ec03c807d01ce07140e587251d76181c89484f90af5039e10a822d0cea08ec11984610fda15f40738580846743dc33a87251fba146c33982470afa13cc00282330b4628cc0f289a2848f01e403f846908ca16a47868eff05d21744785423b85661604230845b1e6508de3e08a468463264c506835912bd08b61a88675045a1b6c97b822d0db6001405182311bf208ce11b82330c2a2702119c07b00fe08cc7a442378c2a26e2119c2330c2a237a119c7e90f2e4d5430a8956846308b436d800500f601fc7fc8971143a23fc9aa87951bf21f9c7a489e2845b0d44a2686e31bf2028c03d807f045a260c51589d513e63d243f486150f2e295c9aa8231122108b61a8944d0dc637e4051822d0466270430a8ff9143908ce03d807f215a15143f3884103ca254c71a891c845b01ec03f807d133e285406f8025224e4862114c1cb0b2107c603d807d236607c44cc8a2b243225920f8d1b30fc201ec03f807d215a144482d898283c71e5c11441d3830a43ac33a8697264e13b418c80d90a3d06de30a8988822b3b6478785db1e05041e44b88ce819b2284060c68b2975025e0608501036e03041a4845913da025c3ca897d00f601f41a282f7128d025e04b889301821bb403d807f00f21d1c3f38fa51e92242c2ec8a24812f045406094970cc60014485810706aa14dc1a586ed00ee0b9c4ba897d03ea025c09080cd0cb6037208ac8c901820a940f141078f6e03060e981150182289403d807f000a242c0dd89ed03b2224c1c28a69215a1fa43cb810683c7185c52840c1800a07c4060822d046613fc27c81e284671fa43cb935509fe2562116c4ff11c503060dd807f09f223a406088ce83e323bc0f889f709e62774095896503eb45dc9aa41f191de1b9c0f889dd03b207d443e41f1a55225920f5d35512c9078e03d807f1e92433c4ec41d3822a290450a84f913fa124403d807f000a144407987e90f2e4d5406f41bb8256426208ac11501670cdc05940cb85d201e403e80cb03763b3c76a86070ba23b72065c2e9035201e403e8ee70c0e032a0ddc0790ba61754783860715c906a603f807920c23b5a08ac1a914a2185c46481150c2a273a0d4c1a9077e224a0d4c1a9000a242a0d4c1a9036f232430c947b139d06a60d4871b13d906a603d80791f4a1d048d98107a6aa25f205fc999136a08044cf400381aa01740018107017e5094a1388270116035430a8cb7182a12343818c6d0b662232083c0d500060174a13882521ae02fc04580370c2e185465d8b41182a31b471c8175198502fe06a805d000601b604580538c2a32e2001c615006e014c29d805d0116035430b86a1000617f403680bf180e2ccc1a8814500d6053c7d040bfa55620943c290d7104e17f42ce8681006e061c0458617017e2c8c6168df9101e1b7461a40bf8f220d5c86988972a5a22341878267092247c4083406d83ca3422001c053011600dc00181e51a35014e02e808b00a6008c2fe861500da))))) (q (q (q (ReplayFast.packedGroup 6 0x1e003809700f20034033882713061e9403b838106aa1b74315878d01120ba4955897080ef0b3c2a3400d812e01f403b9141059e00342a380ba801b01f404b807721a61e4c3be80072282019c41386850f0e54b4057800d017201ec95593d70ea901ee03e809700ee434c3c9813322820b3c2a38a5680ef0014467807d00f64df41058f9b00ee24ec30a892480f3001c6da8067800a1e4404b807b00f2019c3c8800726aa127c48b40678132019c05b83c50f224d5429c87e30ef601ec03f80d1229614444b240b78f224d5417f89570c32229430a8ff901c101de003808b1275019e3c880e7104a435c05b806700ed026600280fe80ef1e4403b8791000e001404580e080f3041c46a4067817e1e440338077800a237c9aa895680cf01fc03d87e31e921d0c03c950f00ce032c7d2887c80cf543c003800500ee04fc0338099122102fe05f8f9b0f2200144fc88df26aa033205fc0c10c2e02fc3c8810281831f8c3c8809700f601fc03e89e3138e3d2450e835f0182295a05bc615016d040e9aa88a4816f1e44081820b016d040e7cd800501c102de3c8877b000a03fc9ea80b681ff1e4404b807d119e434c46a40e7800a040a065c00511dd030690c8970812f032c003809701aa030401d8a568183025c06580c1000a039c41e800701aa287490688890c3648f451940cb8182025c8af920d1ff23e6c88a893f0afe0fbc21982e916ba06a2060c09728f6030404b800701aa032c24f893a81971bac33b8af71f3610d49e78ff922be483410f91150b4624fc1f78e7316ba032a060c097018203fa081c95926aa238a04cc7910e8601ec03c9355013103fe413800501cf1e4400380d501c34d5c47f40c18182209a066c8a50fc61dec03d807f04160c0c30c865d12ae1444a00841312c903063c8877b00f601f400280c126aa1cf446740c1800a2354070891681333e944314097800e025c04889a3011606da04bc007012e098400189a2812f001446d800723ba2472003c099012e001446d800701821d143be8ea71239030604c8097000a236c03c8007024a01ec0c840bf800a227205bd355122d02660eb800680971e3c8fb4007800e217c003800510b2012c429807b00fa0264141937d10c50266003804b10a6001442c82f300f201f4142820b04223e6c443404b8096001c03f8099000a02dc06084f3019a21f4441885910ee02fc86740cd812e02dc0eb81d9133d03060028007012e030446d81d710b1030605b8099012e030406681d9004903369dd8a1503ca2662060c099000e01ec03f887d10e23d2405fc7e90f2e4d5443140b7809613f4025807b00fe02dc3a087e1236602fc7a48511092213dc4ec40bf800a02640f588ee816f001404c800700f601e405f80b710fa23bc7d289dc817f001c04b807b00f221a446d8fa5131902de00381d7000a21640dd88708133026405f80b7130502fe05b820101be02fc05b800710c502de0038099016e030444c820103ca220a060c099009602fc06080cd09fa291a066c005040200d40fa8201000a049401a40c1817e01ec03c80c1000a080401a8fbd0049030604c807b00f227cc06087950e8e3e9405d40c181324d5405d40bf8132077c05b40bb800a244205bc505000e025c05d80be8133025c00380c110d202dc04c804b0cea01ec03c86e324ce44c44c6898912a618544d18f9b045e3ef446d40c183ca02da04cc00701c603040ef8863013221dc3cb83a48183001c04b80bb83b221a205bc04b000e025c03d8079016e21a44cf86e50a560a644a988db26aa1e543a38fa509fa263202bc00500ad02de00381d71106024414888870c2a21b204cc007012e01ec03e8863243221a2025c097135e001c0eb8892800f001c4be8007000a242c04c88c900f601f40fa937d0242082c4e589cf0c2a012a04cc00700f601f4002890b12fa4df4105821100973e6c5284007812e1404003400b82560092003c00b000e01ec03f807906e6012c05b8983122e0d7404c40b7800e002c02583730cea01ec03f8079016e25341ab8fe51df2065c0cc8f72816f001c005804b06e601ec03f807906b202667f280bb1df1012e03d807f12a626d44cf891d06c247343ca87970fce210c856913d1c72266429f94bd1325002e03d804b0a7e02640058953123a47348f98e348017001404c804b0a7e01ec03e800b11aa0304467400b8016012c29f8099016e03340f280de819b01ec03e94bb26fa1a1c345820b04220ba42d0893a816f01ec03e80cd114902660038a4703ca26d2025c07d016e0264025807901763b9204cc0b70132486c174409989f2172c05b804b000e01e403e8e8701fe02640818a0d0176039c572410380f601f42a4868712be4d8c4c940ff816e012c00385cb1d0e03fc05dc199017503fe03c807d15ca176c76780ff23de3b7a07fc07900fa08c4073c4c91ea63aaa05dc197208d02de02580b70016181c371864b08ae53a407f8033095605dc23e872e816f181c9e9404b8096181c025800b0e4601ec03c93d30c0253a400f80f505d2027c75c8ec90ba63b1a04fc42d1b85012e03d807d1c1a3f5402580b71fa6152c0058589013d02de21684570736183429883ac813f217445e404b80f601f47ea861b1c1a001c005807b00fa02642c48fd3085a47fc0258f2f02ca391204cc07b00fa267c52380df26c6) (ReplayFast.packedGroup 6 0x336159808b0119032e624807319b200145f1809b019603346858c9b013a035e0eb8aee819b03046ab40cb989223f40028be3019601cc66c809b107a1dec38c81df15dd032e0398cd906ba04eca898d5081372dcc04d80c580e6336404881e51aad01ce0658b7300e6026e30b8d5c80e701cc57780c5000a2f8c04d92930cce0334685911d0b86171469783af041625aa066c0cb0c322dca039c0cb16e6026c373834b019a357414a8072819b239c065c139013503160028be305ea326a04dc08d013603546ae409b811a001404d8be2818318540488d5c8137312413091dc80e71864685404380860314665404380ce010c5a193e90b46170c1e38619196d010e02180c5044e332a021c0c1004a33440218549198a1514663853f0196333c4c7809b03e601cc29888d70de21212021c0cb05c6333c0218ccd19a21a1c06080250e0e444430d846b0c99032e0218ccd19a21a1c0608025019a032c0ac8a5d07ad032e0028c170196082c5db8b4304223e6c66540cd99a20304012854909f23312065c0c1004a334427c8cc50dc62edc3df93dc818b03040018ccf0c2a32dc30b8b430dc64ee2060d3fb01224fa2021c0c10122332c9f380c10dd2010a060c0f523a218a4667800319964994a76864d085205cc4cb40bf8af21bdc95b40bd81ae036c1b6863520ed02ee1138b6b0c3227e468240b9844e2dac30c8d04800f001ca0240b7800e156205ac00728d102c600392da815f001c92840ab800e1caa054c0070e4d029e003919e813f001c4114099800e464204bc03520a2037a043cd291a1a34144d48d1c80ff078c38b407b83b2075c66f404f803a01e4027812f1ae6088c19240798076088c0a5833080df0014a4140279a6e4f2c57a401d803a35d40138b810c3227e468b4051a7f6000a013c01d1ff235d200ec027003a3392013c61528f6345a010c12b26c1007600e86151a2d007600e81e51add0076374861727722e02007c00f00f601e432284510a7e113401083f500a2181c3018027003a470c0ad84d7006219cc03f86b50d760c2c39894e502b614fc39c857f004e470c01884d7010e01bc139811b05fa07ec05581f7040617240ff8209066e032203fc641071602da018c6b10d720e2c90a401d84e6007408b8119013e01fc33940278cd21ab4271814529ca056c3798031004e1acc35d80a8804f0fec29184bf004e140a03fcdb31bba09dc6f240518c0e418c13990450f7209d4060900280430fd4010810d02ca3d5a010c3f520da00840ad83f520da380c13984d709c601fc829827704ea3bfc806808100a207f203fc4e309ae0fd470182c680fb516c0a0402180660fd4139815b09ae138c03e80211c0609cc13b82751dfe4034219818f097101f6a63905280f301ec00784510a7e01f403c845108aa0fd484983f520e202c413991ff1e0e09dc14090592026015441d407988aa114403d807921260bac05d407d87ea029a03dc45108aa01ec03c8fb680f7003c29f80cb001e114403c80bf0c8a3e3a03cc3f5001f01ec2268451088e115405a800f1f3a3ee47e08fb102ca3c9403e8079007e0fc47d6407d8746021c6e88e8709be13542788603022624b432c830d1eea5164759827b013101e62e585ed015e3e02007c451088e01f403f94a70172025ca53844708a2381405e84f529ca3fac30194bf022e055c8e180d7214e003c81c860720aa07bc19d80df0a9a01e205cc0971c0a02e43018421297d02e626b85e5022e139a04bc6f302ca3d6203fc07d0882025a03ec451088e115485d84e10de605947b1407b88a2111c22a844106fa01ec03e8fc1213a42ec03f84e10b5202e203ec07b00fa0df4228845507ea424c05dc0b1016e1bca058c1651eb501f603d845108aa0fd47db407b88a2111c29f807d016202ec03d80c501970fd422540c587ea02fe05f86071f0d02fe139827704ea3abc0608f70817702c403e844d08a202fc06280bb07ea418a05dc607017503161fa908a817702ec1fa87b88177021c07c81a107ea02ea060c051013d02fe058807d089a114405f83f50c060df483680bb059a071c1b840bb86fe02ec85240bf87ea0df405f844d08a20304836837f214903061be80bf08a202ec6f280c1297e02e605c86ad0289030605b810881770dfc05d40bf8b62470c90a8170817709cc05d8ef7013e0144303900704ea412a05dc2770c0e412a058c07d089a114422384410a7e02c405d807f294e381483780c109ae138c3018673022e02fa05dc0bb20e63a1427085b106fe42aa05dc0bb20de03043018e0502fe02fe8e180be818316c405fc37f214d02ee1be806f09c217b42f485e304be02e690a818881630df47ce8fb91f6218a405b8e8680fb0df42268451088e02d4322807d1f3a3ee47d880b1016f13e40a240b187460fc459f8e871f5a3e042e5803f015f01c438491810eba02663038f8a80fb19142268451088e02d403e908d212a13841d18e8707e22cfc2e59087000200fc038870923021d74303904880fb1104128807d012f18a403fc4e107da00c48f5407d8582191422884470882529c16b900f00fa037407b8f0104f6181c82a407d84e61914807806f018a181c82a827b01623c0203dcf9307ea3e3a03cc2b104d61e641b440779b1a08046bf40678c561b74044404185ea220494a87790b7e4762006c1210081)) (q (ReplayFast.packedGroup 6 0x1dfc05580b100c60c9a018c03100331a14470814d003100c61ae8685006e1a8401c8031000a2a5402282350ba642cc1f282cf00ab082c268404586ba50e438291d2807300dc1ae86850d4a20e441388250ef6435c01c81df0a8a2bd409d80b9000a2a5201cc6850d4a20c43d4835d06ea187430f8afb0702076c0e78a2f0d0a1a94413877b00ae1f9404c4031804607cc10591dd005f077c02b402388fa0772009d4390b8e1e1c30d80fa801f003c004c0950702174c004400f8cfe1a84167800f054e004c2e3817b08aa007e07781b30131004e11a85d309a2082c865400f8d421c5ca51879304161e24a1d84d080131e9c3c494388003002400086b107b10026004800f00021adc35893c3235a4cf422d801f0c950026011802f0cc6198400985f7000219d40188da11bc237dc6ed80eb055246b412f8dfd0baa023402e80090bfd00c600091ad0d621ae401886cd004500c61c580388027004c241800f0cc600c40228e211bbe09a41cc40458062004c2418487005e003c33186610d62199405f856f047a0f0c01582c908ed00c60098483090e003c22d80010d6e1ae4358864b003e0e2c0188102807319dc33a8038805f0fd4009401f8d9e0b34114400f803e004c00086b10cea19e424383f507f6192c0078de91c021d943888777005e4d044ff402f800237a401790971bf5003e00086b10c960fec1fa84870cea19e44ff84c126820524017800f1bc6379401f839108a20f7c3dd871301d201c2007c00f08a201146fa9001229e1d92022c45101d606fc15580b6801f03ac02f8dff1bee1d940df82ab0e1a399c00780a6805f49dc0d04023802619d433c89fe803f004c33a867913fe007c00983f52681007e6d580011b3a004c35886750cf227fc26084e11b4a0194228848707f6192c6d68da3004640040d087bb1b420aac0df80ef0155004e00093c2801320043b980f905b1000607280090d6e19dc35886750cf219ec000824b04a2095c02a8013028203246dc8dbb1b2600f4074816300e200bc38485b10a0646046df82b513ca1ed46e083f50b31004e000825700121adc35886750cf219ec0c3801f00263d4c6ca80d3021e064c28182131b220b542c384831b46100c6d48599008a4b542218da68027000412b824b003e366c03182511b32015400486b70cee198c33086b90d6219d433c867b0cca46f46cb81a50e5204849d2807d035a03dc6ca85030b0e023c2418da90b3214fc07885f70be60bbc1f882c10902368c06e8da10b7a157419182b518763144009886a81e319dc33a867b233236942ea808d00e607340a78c60811f366c33b86630cc207840788da907ea11ec1fd8dc31b4a17dc6d182e10baa16f4677401f80121adc35c816302ca007c0d18f531b6d007e000816301d2061c12880090cea19e433d807d1b92140c01e8f4f0b0e1c2c38791a70e9a041c0878193028636c400f808f04e62404a748dca820f03a40c386751b8e06b40f480f986fa051203ec6b70d7219e433d8f530371015600486b70d721ac433c867b1b5a03e40b28dd305363d4c02a4001820e00046cf86b70d721ac433c867b12fe05940e0818b00ab043403e40019be600243318661049a094c0008dd507f237bc2ea85f70d6e19dc35c807300aa01ac1ff8dcd1bda053c2de8c60820f1ac416e82ed047d040e33b8675007237aa07fc55f000607e207cc16304ae36b202ac6b70cee1ae435886750cf219ec0a0818c80130c6c00440399232000c499402f8cee19d433c867b019236da004c039005e094c12b8dd5000237cc1fc84011bde00246f84039805e19d417582dd05c6198c07f80390c8a051430691f904b900e633c807905da0b7433a82e30d6e19dc33186b90d6219ec7478103004605141b5825d00720b7c895818b0192015432a865b01f20672081cdd704a237ca07fc2eb005e082c90a825c81cb198c072402f8496093415e86b70cee1ae435886750cf219ec6cf8245003e00bc0a1818b0192230c35b86b90d8503e611c8dea81cf151424789de80f301e4315928f013501e63158a1f00f102ee29b90e6817307cc9e48aa880f301e405d80f901721a4c619861500ce318a05cc69301ce199c68286151a8a02e42e240e781fe262c07340ff8d361a4c6868067264102ee07386930d32023434d867d0cce34ec11180bb1a62312c17980ff252a16740338d5e81ff34341d783b10b86357a05dc2230d261a6c69d80bb187e317462a8c3301fe12bc3e787e10206433a07fc3af0762445463140bb84461a4c05d83250cfa1a4c34c808d01ce1a6c69d80ff0176167417985412482040e20281d081771a4c33381031a8a02ec2e241038d7e013c07f80e70a824bca07fc0e704461a4c34d8d3b0d32023433e80251a3a03fc2ce80671afd03fe1799295075e0ec488a8d7e81f3199c33492fd0d96430a073c693000a039c0338bfa81cf0014349814b29150386211802481b72e845f4944f17c1035e8ec91dd181d03360e48240809b0134097924f01990136066804d04a23e6a026c04d00b21b8c3578667027a1712066c6e313221942065c37300b25002062c68d1235030630d8e5081371b7432586d311161b42039c073018a3572039c8fd019635940608003011a01cc66c809b0566035a060c0cb1aca026c060803702220232060c0cb1aca026c06680c11a15) (ReplayFast.packedGroup 6 0x5bc37c8495033e0c1413187790ca61bfa069ce4700ef14c40134069830e1bac069405f960a01a403b8cad000e14cc092910102d61de43c081d70fc246cc3a38cf11ed60644277827f1abe2e2489c805f0aa501de0348587160a049403b8cad22021de43fb8c6280d32c140928d4501ba14ac656910125521de43c08d5f23661d1c2b081d702d233c47b58fa500d209fc5c440dd800e32b46a28b05024a3992009c01319e1030e3d7826d0201012e678804b018646d41418b88804f0d2c01340d385ca02aa025c04b1c910346656877b22024764298812102d20e0c5c4879105ea09f4a5980cd9b1a03261af88f0817700145fd406d8c2a2f82029c06d00a61b8c05d8cd70c2e4ee45a2405380a602ee026806d80da336a006d1d92202082c006405380a6335a036c06d19ae00145dc94251f36082c86093fd0085000600080ba817f000487340b9800210d205bc00103a902c600081228157000497b40a58002117204fc001222d01ee000919280df00048744069800243f202fc00121fd00ae27f802a80bb1a444e4402b814a001427d805d000600ac278805f007602ac0178a671741017e27884fb00ba000c341802b00be001400383c50a7203fc35388270ef61f8c04f405d89e213ec015805f000e017436e947109750176034805d1c7601bc03d40ab800600bc3418c0f239e2e82053cc0305ea32d2015c4fb07a600aa040c0df19ce35542d38c588057088c01584f100be15ec07f8217010101a606f8c5d1ab21fe46c3402b80be13c4111857b00d200ac16180ff28f602061b980a680d3093c05181370262020403440a7828a08e4840409f86de44442358437080a142c866865d17c23fcc576408f83b22c1203dcac101bd01be0ec8a771559017e1e280d080bb076457840578cae4e1a02ad1151f3610a4a00404f80021ec2022c07918ca279c6a34027800240ea00ed1451225004e00089a680230004a4b400980020d2c37582e708724bdc003c00709f2001c02680070a020014027800700122f7402b80f28013001c00484ff0022013c0098c4f188630dc09586171352211c5934013800e002427f8011009e004c30b813916dd004e34582f30026155c2aa8d2b029e4bc4095848d09261f3c39a87870dfe059c94f832d0b3e16740748363013d004e35f857b000e1b9c013834b029e0152004c04f0012001c6698cdf1776306c2a492f309fe010a008c0071a9e13fc69b800517d24aa46504009802200240038005009a2fa2008c001000e009c00886e321d2002403740118012185c0028b148013004c30b80090b0e013c003805d05e60d7400887ff09e60112004c05f003a001c27e8009000d017e00e8007011e013402f807b1a6d023e0278011189d01ee003812b003a13dc9c5804480bb017c003401d8c2e004e0f28013009e001c62784ff0021004e0038013003a13dc5b7401d809e004c593835d05e6001c94f84fd0f0e124c5b240138002001c37280bb004d00460f2835d142200944c5946702561de43bd801121ae1e949ce935d07020adc0d9845501de02d2004c04d1ad1001e027807b003a009c055800704e6023c6708c5106ba01748f380a71ae200145f48013001223846b440a7803a02ac03d800704e6009c0478c5119420bdc670835d2436098c9b8833e8027009c03d800704e6023c05581e519c1001e055800719423fe40094007802602ac05880071ff2029a058c0ab00f63fe467040138156009c0478b7a800f0d6400e867f004e001c7ff93972806003e1058224800f02ac0038ff918a1001e03d8007002600741ac82f501563fe450c800e802702ac5be8ff91ae1001e1ac82f5015600742e5921b04c652cca5187970f22082c42187a51f36206450291f718a211540d98007002502ae000801d011616bc01380030f620c5202ec8270ef601ec670800519422fa48ec82f500b9029e0028be881371bac076407b803a009c002809b01562fa403d81a7014e4e3c69b407b813601ec18a40ab81aa0072053c00517d2009c0d3812b1a6d026e7fc8f9b0dd60f04120409584fa48e200ec01d1a2a06d47fc801d0bcd023e2d180cc803b00744fc8d7280f70004013853d25e9007600080270a7a4bd4651801d19c60d64013861716fe030c0028bec803b0074013821b003a2dfc0338e6080bb20c43d488270f2247dc46594b2804f009c03d805c80bf01346284027804e140402f4027804e2be40eb8ce280f7024402fc05f096a009c03d407d81de026202fc02700f62b2202ec027005e00dc628402780be02cc0138d730c2e2dfc3758ab0804f01f402f805d006e009a03ec05f00ba01f401d8037003a314457a867f0b9d01f602f80b31ae601f405983490dd63484192407d8166521a02fc05f13f202cc7fc85e680bf01744fc81f304163fe48ee94f880bb00140598bed006e2fa44fc80051ff22c5430c8bca80af2e740a78a631755015619b83891f3d01160268d4e805f00bc01b8005177e0bcc95e8acc805f00bc111802f03e618ac947809b0a8e199ca75402f800a00bc413849e805f00bc01b8bfd160e1dec7534039800a2ff2018c0ef007100be01886a100ae0b3c0178045046a017430d805507c9017601b864d26ce075c581402f806e00c40028057059e2a545fc88b30dd200ba02bc057292900e601c862080af159c3d340398f42))) (q (q (ReplayFast.packedGroup 6 0x193c92980d9215d00be06782710ec2275c929402d819e4d2405e88d30e5d004e17a82f30075004600280110a1a0b9c009826904b60e4a009c0110416098c7fc800328f625dc016806900261c6c072802f00a21854065405186121de430a91b301a248e4023402f805e029c05093f50091004e008826304163fe44448977005a0144034947b0006001c30a801280a3037c030805106c2025a034c50d011a25dc0168015072611ac17386eb002222241058263034e01a408d800706aa038404b401180fe14340468349251a0b9c37580052342252c00881a700d2046c003824906aa0e4c00a846b018e0386535802f00aa108c02440c7806a038406f407fa51a0b9c37580c6802702b402b80d10ec6011a006c77b0f220032007c0db00ae032c05c80bb008e0324068854928c205b4007807e8007000c0094069800601a2053c003014d021e001808681e3000c72c4075800601d2077c003035503b60018154811b000c04640a180060282075c00311e103960018bda81bb000c17240db8006246206bc003299d0356001889481a7000c68240d1800630ca066c00316bd032e0018bd28193000c68640bb8006330205cc0031a3902b60018adc8157000c541409980062f0a049c003187d023e0018b6a8117000c5c2408180062d3a035c003172101860018c5c80b7000c67c4057800634a202ac003196901460018d868097000c635404980063532023c003191501160018b3c8077000c60940398006324a017c0031805009e0018b2c8047000c586401d80062dd200cc0031635005e0018a9880132b9c001c01d002e00640048003004600bc0234023a22a0f2c004401da7f6005c00c8003003a07cc1138a80803b00ac004401780464fec00c8009004613c429d86a1017e009c0a280170dba0064004802314b2000c27886830d4e0d4429d800506e624cc0498f95029e2f8400e8c98804f0064004802306a238a401581b109e2000c52c800500b614ec35081450d0601ac3538827104a1dec3c287d90102036c9d9812105f23872011c0090056008c00c8003124600240158023004e0794115402789f60022011c009005612cc16180088033002486086a100060064004802b00460ccc0a340238006002400c802b1676002401d802b043a0bac37583610b05006600481a7001200ac0f9820b00063fe4002803b09e2313422c86a7104e1c6c3bd87e32a56001c0fc836f01ae3f14045400980123fe400c40098046002200ec17d104d002600e800927ee02ac012401d804e000c0118019001201e437580b9000e0e4ca95846b003a186c41290d7008a19fc43d89db0d89009e001800900f2001402592cd228a209ca3d81f30416015a011d3fb003300640118f9b0416477400440238032008c592861913f2309a011c0230032026c0284023803200249e58a6f0c3227e455040198032000c0138ccb00f2351c61d80231251009e00c947b1251006600c812b001100669c78009800a000c00480190cfe009c54a829300722c64966937f203a001c8a28619104e2f3c3e889731436012425840398006009c0028039177e0024444854280730014001802700120df49fd8624804f3fe400489f903e6087c00c867f228a209486b808e803301e400c80030072168c7cd936913f2032a00cc00500f2000c01c85a326d22c748af80550269002603c80030012024401c8537000a009c5df80191741002603c806100123fe404d40098dd60bac00291a1006a000c01c801d179e209486b8009126d0186002800300c202645d74061800a01e4001806100723fe458e861913f22f52030c005000601845df80999ff20142030c67f000a00d400183591eaa1a9c4ca8e7b21b6209c418853f0a9e153400381e70f221ea4964853102f247dc15683f711f62f8404c873904f20182055c1e50085028e24280c28127000c2e08c64811f500402c83550ec20954362405f9042001a028c5a300ce213c02f400380a2000a045ca9b176617345f24077814614f400282e316260b2a001c0d5000500de2908006800700dc045877b0d42000c2418537028a033c1b980770c2e249c0c08121265e1ed472e408b904e000c46e80cf1a6901de30a861701162194588405f81963e6a025c94917f9011e01583348027011c0258013008e017c05d40479afe023c0258cf1017635fc65682f5008e363403b8007255a35142788d5f14ee318a025c0bb008e012c1be8d8d195a042c17a80931abe154c3448a4b0d8e0b3c41e88430ef61e4405691d929662c14105826304ea261c5c440939c8632b4025800709de108c6a24047808e2c1401d8092808f011c65640a9a2764a7a023c00517f60bd40238007255a3514054802b11e102a60028bfb05ea011c00392ad02ea3512025c183008f011c250800517f601dc05488f1106603344568cad021605a402540a980ee33c40278e42808f011c6c686dd01560d4406440479abe034c656868900ee33c40028bfb06b20bd402386c7107a1e440688340808f00145fd82f500ee33c41ac8531030e141429f855701521dec3c88305060652cc1a08105008e07b40b4816f0a4a1cec3a9821904e6104c47840a98aae155403b8cf106b21a240028bfb149a1e9441e83810d8a03bc15680a9230603744d8812b09f6351206ec557000a2fec17a807719e20d6434481870a0a) (ReplayFast.packedGroup 6 0x186c01d80030086287c01a80a700da012a008c01f003a176c009859d05e61a1c00886c10646005440e87db09a6014200ac05309e20132008c01f00220bcc3c3803b0081004600f80170026186c0278705108600ac01984f1002200dc8ed8049002900ae17986870b3a00ac40e404f8026007c34382f30b3a20740278053805600ca027c4f100834a7c01b402b891a014200fc01d00c6005c009859d05e6187430f868706ba007ca6b805500821e9440e84c50076013a00ec01700260bcc30e861f005644342bb801c809b00dc246804c8057004c2ce82f30d0e013401d8037091a20743c3805c802f185c009c0030026186c00b80430c3200aa028c03b006d004e001835d05e6186c028910d0f121e9c1c0801310dd01461798b990d0e187c30e801700c6175c028835d05e6186c04a8053002621bc054405380763262028c2f306062454a308f910ef206cc16991b30dfe13140f280b50a0e123c8e68c9109e2326200bc61b00a2000c024801680a3186c029803b00a10106020838080a70bcc30e861f0d0e186c029405580824bea029c00306ba0124460801f253d0146001804916e1013e179803706ba187430f86870c36185c02785d30652007c02488b4809f00dc343835d0c2e1674179861b009e0e043d2877b103a0c142458013024200dc0eb812b00922d8c53c853b119a1922027c61d006e1a1c1ae86170c3e0074031801f29ae01060d7807c803f1c143c488430f4e1b1c00f8380803b1674179835d0d0e0ca40bd81b30f161e243f987a70bc20e04032807c8017185c005801d001a2ca200ec6170016079400e400b85c616bc02780410015013e30a85af00a2075c09381e5009e30b2028c013060201bc0f28b92809b003c019404b97922f545cb80a7005d000607a80008017002c1b3404987ae0002023c00b12650116005843c808735ac0004041aa4a000201dc4f9000100e60058ce8806f002c02940338016010a017c00b176900ae0058cbc8053002c5df402780162f12011c00b184100760058b208037002c587401780162d2a00ac00b1691004e3718000802313f4000400f89fe0002006c5010001002e05980008013002c01a400782b20002001c04d0003000c86080008007001c00480030c2a03ac006804f03ca02e2006c0070012000c0eb80c4800f000c003802f001300ac000400780024304015801101d500060028001000e1864004802d01d6005c00680ab0122023c022803b2a3a1de486b800f1c961722007c009000203ac37580832802003c30d8088801f00240168001000e1864035808d0d0e03ac362835500b1003603585a3013607242e280450102486c2a5820b01820232003c009000203ac2d1802d00ae03340028017000e026c2e280ef0176082c0674007801200040758005002e031c06985a31f364fbc2e140018012004c0038187000209cc004802d001a00547cd80030c2a034c02b8359000a005c0638151001e067c3d2820f03b6461c8fb4015801a001c0008009005a082c11380030c2a034c02b80b1001f0d640c3801105ea0c0c0a880f129461de441e806104c6027c90d865301c600cc046400d80220024006400780220004004800f000e003600680ba801f0374042801b005203549528e4100d201ea003c001001200b40078f9b000618540698057015a0d64034804f017e02e400380c9003a021a007c00f0012005200ec15f23c1005606886150195003e002800e800f0144003807f00f2028a003c069006e001c04c80970145003e1ab80dd001200b40088001002e3fe400188550c2a015c0568069009e003c05f80510eae14fc01b8007013205a404b91b5090a082c0614001802200240008013801a011a000c009005a000402b800d8c2a3fe400140018002002406980d70c2a004c0018017012205cc7cd8025011a082ca44899a800300240068005002e000430a8003012202f2000c0bb01720d643748001025202b2006c423002e0034009c615000608bc7cd400d83ca02ea004c02d001227e40018617002600740358689008a003400a88890156011403580751d120284571401591ba02342ce8617011e007424688650082005a009d3fb001b140c004c9f9000600b423e831b011a167400a80270022038c052800900b6012402a804b000a4ee4a8480170d66027402f8243004500264fc8003004e038c052802d0022036c18d808d002a167423e800505c64ee4a8480170c9a1acc009861b244e20f440e805f091e009401c80930ec60034004405f8142017c4d580b6804f00b44fc80030636023400a859d0c2e023c022806b01da009c17b800528f6005c04084f50116039c41a805e807700ec04540cfa94609e442640cb844e000a063c0d3025a02b2062c615015902f630a861900063fe404540b780f201fc2c840b1800a005a053c54906ba03f2003c523000d0286209800681331054003409782ee001a03fc56d000d01e62b8800680d314c400340618a56001a028c4a1000d006603c8d46802f014400b81d70131005e0288099002e018400186170032013c033c1e5006901862d189f9019618649b4801880a3004400c86170c32000c4fc80ca807702ac0ef808080670314064402f8c2a02ea016c12f00ce052c016835f01d500b60a5862b0dba088c05880b70cce0e64305802d005e00cc39787ed0832)) (q (ReplayFast.packedGroup 3 0x7945b693fb0049006e007802d0089005e0078011005a000c003803b0036006400b401b9ac2005401b401982561a3c179848d029e124c39a87870fb6059c94f805d099a133c07483dd015e1c34038803d007e51b49d040178066005400c4011801e00b4001800b18ca001c61d8011004220f40239226802b00442614007800e00340334007800e006c00186170051001e9fd8035000e00b402480270c360884028400788d6001a009c35d22661de43bd90d70f0a1e949ce935d29ae0e040088455055a06f401840118022186c00580490086000c19a4011800a004c008861b0086000c0148615005d004e00880050d7e) (q (ReplayFast.packedGroup 2 0x46008802d11da01dc4814011800600b46c5400b8026002a007c0050021002600780088033003c0ae4017801e352a00ac00f0066004400380010046262c0284011807600440038017003200dc00a803b006e00b40f2800d1ab5005e007803b002e001c00882f3005a00cc00a8d3300364a7c3c3877b27ae) (ReplayFast.packedGroup 1 0x4006800f0022004c0028003007235f400380090015004e00281e5002900460078005000e00b400b8011003200ec039848d09621f5c3c1913318d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31078 : (runProg 6 (evenMask 217) (s31078,get4 s31078 0) p31078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h84 h91 h93 h100 h108 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u120 (R u100 (R u84 Z2711 84) 100) 120)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,Z7516,(R u1 Z3 1)⟩,⟨(R u65 Z851 65),Z4598,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5411,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),Z6618,(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4094,(R Z7738 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z4932,Z1088,Z1088⟩,⟨(R u120 Z2072 120),(R Z5533 u93 93),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3020 57),Z6871,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z386 u80 80),Z4292,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1296,Z5041,Z1296,Z1296⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5711,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3333,Z7017,Z3333,Z3333⟩⟩,⟨⟨(R Z649 u93 93),(R Z4418 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5291,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2451,Z5842,Z2451,Z2451⟩,⟨Z3569,Z7222,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3840,Z7582,(R u65 Z23 65)⟩,⟨Z899,Z4631,Z899,Z899⟩,⟨Z1931,(R Z5438 u91 91),Z1931,Z1931⟩,⟨(R (R Z2848 u53 53) u56 56),Z6741,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z292,(R Z4195 u91 91),(R (R Z7768 u28 28) u116 116),Z292⟩,⟨(R Z1127 u118 118),(R Z4955 u91 91),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2121 121),(R Z5560 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,Z6898,Z3071,Z3071⟩⟩,⟨⟨Z440,(R Z4325 u91 91),Z440,Z440⟩,⟨Z1355,(R Z5209 u91 91),Z1355,Z1355⟩,⟨(R Z2342 u125 125),Z5741,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,Z7046,Z3382,Z3382⟩⟩,⟨⟨(R Z700 u80 80),Z4446,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1695 65),(R Z5321 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z5994,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,(R (R Z7255 u28 28) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,Z7634,(R u1 Z40 1)⟩,⟨Z943,Z4667,Z943,Z943⟩,⟨Z1977,(R Z5472 u91 91),Z1977,Z1977⟩,⟨(R u120 Z2912 120),Z6763,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4229,Z7834,(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z4977 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,Z5606,Z2189,Z2189⟩,⟨Z3231,Z6925,Z3231,Z3231⟩⟩,⟨⟨(R Z489 u76 76),(R Z4351 u91 91),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5236,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,Z5772,Z2402,Z2402⟩,⟨Z3451,(R Z7097 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z742 71),Z4523,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,Z5347,Z1744,Z1744⟩,⟨(R Z2584 u58 58),Z6142,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3668,Z7286,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4064 u91 91),Z7677,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4706,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2018 71),(R Z5494 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),Z6815,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4274,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),Z5014,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2224 108),Z5626,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u126 Z3294 126),Z6975,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4388 u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1566,Z5267,Z1566,Z1566⟩,⟨Z2428,Z5806,Z2428,Z2428⟩,⟨Z3517,Z7162,Z3517,Z3517⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),Z4566,(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨(R Z1788 u36 36),Z5384,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2637,Z6498,Z2637,Z2637⟩,⟨Z3733,(R (R Z7360 u28 28) u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3799,Z7533,(R u1 Z7 1)⟩,⟨Z859,Z4616,Z859,Z859⟩,⟨(R Z1894 u53 53),(R (R Z5421 u91 91) u93 93),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2764 117),Z6714,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z247,Z4100,(R (R Z7746 u28 28) u116 116),Z247⟩,⟨Z1104,(R Z4938 u93 93),Z1104,Z1104⟩,⟨(R u120 Z2076 120),(R Z5537 u93 93),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3030 57),Z6884,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4306,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5049,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z5718,Z2310,Z2310⟩,⟨Z3351,Z7024,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z653 16),Z4427,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1655 u80 80),Z5301,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u16 Z2463 16),Z5855,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3575,Z7232,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R Z7591 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z904 84),Z4646,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1951,(R Z5455 u91 91),Z1951,Z1951⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6748,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨Z296,Z4202,(R Z7780 u116 116),Z296⟩,⟨(R u7 Z1135 7),(R Z4960 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z5570 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6903,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z455 12),(R Z4330 u91 91),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R Z1363 u28 28),(R Z5215 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2347 u125 125),Z5752,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,(R Z7051 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z704 u80 80),Z4451,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1703 65),(R Z5329 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6010,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3619,(R Z7263 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3935,(R Z7647 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z999 84),Z4672,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1987 7),(R Z5476 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6770,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4247,(R Z7846 u116 116),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z4983,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,Z5610,Z2207,Z2207⟩,⟨Z3246,Z6931,Z3246,Z3246⟩⟩,⟨⟨Z493,(R Z4364 u91 91),Z493,Z493⟩,⟨(R u126 Z1541 126),Z5240,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2407,Z5781,Z2407,Z2407⟩,⟨Z3469,Z7112,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z749 71),Z4532,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1751 100),Z5364,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6178,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3691,(R Z7322 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4071,Z7699,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1047 u53 53),Z4731,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2023 71),(R Z5502 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),Z6833,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4279,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u120 Z1224 120),Z5021,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2234,Z5633,Z2234,Z2234⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6981,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z599,(R Z4393 u93 93),Z599,Z599⟩,⟨Z1577,Z5271,Z1577,Z1577⟩,⟨Z2435,Z5817,Z2435,Z2435⟩,⟨Z3524,Z7181,Z3524,Z3524⟩⟩,⟨⟨(R u16 Z782 16),Z4571,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u100 Z1797 100),Z5391,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2656,Z6522,Z2656,Z2656⟩,⟨Z3741,Z7377,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3822,(R Z7550 u116 116),(R u1 Z15 1)⟩,⟨Z882,Z4621,Z882,Z882⟩,⟨(R u117 Z1903 117),(R (R Z5426 u91 91) u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6725,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z269,Z4114,(R (R Z7752 u28 28) u116 116),Z269⟩,⟨Z1110,Z4944,Z1110,Z1110⟩,⟨(R u57 Z2095 57),(R Z5545 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),Z6889,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4311,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,Z5197,Z1322,Z1322⟩,⟨(R (R Z2320 u46 46) u61 61),Z5725,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,(R Z7036 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4434,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5312,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2485 108),Z5954,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3591,Z7242,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R Z7596 u28 28),(R u65 Z32 65)⟩,⟨Z910,Z4650,Z910,Z910⟩,⟨Z1957,(R Z5459 u91 91),Z1957,Z1957⟩,⟨(R u120 Z2856 120),(R Z6754 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4212,(R Z7789 u116 116),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R Z4966 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5579 u93 93),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3200 126),Z6911,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z473,(R Z4339 u91 91),Z473,Z473⟩,⟨(R u84 Z1431 84),(R Z5222 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2384 126),Z5759,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,Z7057,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4464,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1729,(R Z5335 u93 93),Z1729,Z1729⟩,⟨Z2564,Z6034,Z2564,Z2564⟩,⟨Z3642,Z7273,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3967,Z7661,(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),Z4687,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1995 7),(R Z5482 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6776,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4256 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1184,Z4990,Z1184,Z1184⟩,⟨(R Z2214 u44 44),Z5616,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3258 u125 125),(R Z6961 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z512,(R Z4370 u93 93),Z512,Z512⟩,⟨(R u126 Z1546 126),Z5246,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2412,Z5791,Z2412,Z2412⟩,⟨Z3489,(R (R Z7135 u28 28) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u12 Z764 12) 16),Z4548,(R u16 (R u12 Z764 12) 16),(R u16 (R u12 Z764 12) 16)⟩,⟨Z1755,Z5368,Z1755,Z1755⟩,⟨Z2619,Z6214,Z2619,Z2619⟩,⟨Z3708,Z7337,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4083,Z7717,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1070 u93 93),(R Z4923 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z5512 u93 93),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u121 Z2963 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4284,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1235,Z5027,Z1235,Z1235⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5641,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3318,(R Z6994 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z623,(R Z4399 u93 93),Z623,Z623⟩,⟨(R (R Z1600 u91 91) u93 93),Z5279,(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨Z2440,Z5823,Z2440,Z2440⟩,⟨Z3546,Z7208,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z825 1),Z4586,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5397,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2660 u116 116),(R Z6550 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3756,(R Z7386 u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R Z7568 u28 28),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),Z4625,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1919,(R Z5434 u91 91),Z1919,Z1919⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6735,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z288,Z4119,(R (R Z7757 u28 28) u116 116),Z288⟩,⟨Z1119,Z4950,Z1119,Z1119⟩,⟨(R u57 Z2102 57),(R Z5553 u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3055 121),Z6893,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4316 u91 91) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1337,Z5202,Z1337,Z1337⟩,⟨Z2332,Z5732,Z2332,Z2332⟩,⟨Z3375,Z7041,Z3375,Z3375⟩⟩,⟨⟨Z687,Z4439,Z687,Z687⟩,⟨(R u1 Z1674 1),(R Z5317 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2504 u80 80),Z5974,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3608,(R Z7250 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,Z7613,(R u1 Z36 1)⟩,⟨Z935,Z4655,Z935,Z935⟩,⟨(R Z1973 u118 118),(R Z5466 u91 91),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u117 Z2863 117),Z6758,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z309 7),Z4224,Z7824,(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R Z4971 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2166 108),Z5599,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3206 126),Z6919,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z485,(R Z4346 u91 91),Z485,Z485⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5228 u93 93),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u126 Z2391 126),Z5763,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3443,Z7062,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),Z4515,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1736 u36 36),Z5343,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u54 Z2572 54),Z6114,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3649,Z7278,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4059,Z7672,(R u65 Z71 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4692,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2010 71),(R Z5488 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z6806,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4262,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5006,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 Z2220 108),Z5620,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3263 u125 125),Z6968,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4383 u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1557,Z5261,Z1557,Z1557⟩,⟨Z2423,Z5800,Z2423,Z2423⟩,⟨Z3501,Z7153,Z3501,Z3501⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),Z4555,(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1777,Z5376,Z1777,Z1777⟩,⟨Z2629,(R Z6410 u28 28),Z2629,Z2629⟩,⟨Z3716,Z7342,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4088,Z7722,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1080 54),Z4928,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u120 Z2064 120),(R Z5516 u93 93),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6857,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4288,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),Z5034,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5652,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3323,Z7003,Z3323,Z3323⟩⟩,⟨⟨Z632,(R Z4404 u93 93),Z632,Z632⟩,⟨(R Z1604 u91 91),Z5285,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2446,Z5831,Z2446,Z2446⟩,⟨Z3563,(R Z7217 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z843 65),Z4592,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5403,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2664 u116 116),Z6578,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3760,Z7495,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R Z7524 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z4602,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5417,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u117 Z2757 117),Z6630,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4095,(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u54 Z1089 54),Z4935,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z5534 u93 93),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u57 Z3021 57),(R Z6872 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,Z4294,Z387,Z387⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5042,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5712,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3337,Z7019,Z3337,Z3337⟩⟩,⟨⟨(R Z650 u93 93),(R Z4419 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1633,Z5292,Z1633,Z1633⟩,⟨Z2452,Z5845,Z2452,Z2452⟩,⟨Z3570,Z7224,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3854,(R Z7588 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z901 84),Z4642,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u54 Z1934 54),(R Z5441 u91 91),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6742,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z293,(R Z4196 u91 91),(R Z7774 u116 116),Z293⟩,⟨(R Z1128 u118 118),(R Z4957 u91 91),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2123 121),(R Z5564 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6899 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4326 u91 91),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1358,(R Z5211 u91 91),Z1358,Z1358⟩,⟨(R Z2344 u125 125),Z5742,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3384,Z7047,Z3384,Z3384⟩⟩,⟨⟨(R Z701 u80 80),Z4447,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1698 65),(R Z5322 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5998,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3614,Z7258,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,Z7637,(R u1 Z41 1)⟩,⟨(R u84 Z950 84),Z4668,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1981 7),(R Z5473 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2913 120),Z6766,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4232,(R Z7835 u116 116),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R Z4978 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2200,Z5607,Z2200,Z2200⟩,⟨(R (R Z3232 u61 61) u64 64),Z6926,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4352 u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5237,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2403,Z5773,Z2403,Z2403⟩,⟨Z3452,Z7098,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z745 71),Z4525,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,Z5350,Z1746,Z1746⟩,⟨(R (R Z2607 u116 116) u118 118),Z6146,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3670,(R Z7290 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4067 u93 93),(R Z7690 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z4707,Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R Z5497 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),Z6820,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4275,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5015,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u108 Z2225 108),Z5630,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6976,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R Z4390 u93 93),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1571,Z5268,Z1571,Z1571⟩,⟨Z2430,Z5809,Z2430,Z2430⟩,⟨Z3519,Z7166,Z3519,Z3519⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),Z4567,(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨(R Z1790 u36 36),Z5385,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2651,Z6502,Z2651,Z2651⟩,⟨Z3735,Z7363,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R Z7537 u116 116),(R u1 Z12 1)⟩,⟨Z864,Z4618,Z864,Z864⟩,⟨(R Z1897 u53 53),(R (R Z5422 u91 91) u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6715,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z261,Z4102,(R Z7748 u28 28),Z261⟩,⟨Z1105,Z4939,Z1105,Z1105⟩,⟨Z2083,(R Z5540 u93 93),Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z6885,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4307,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1315,Z5050,Z1315,Z1315⟩,⟨(R (R Z2316 u46 46) u61 61),Z5720,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,(R Z7025 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z654 16),Z4430,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1656 u80 80),Z5302,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5856,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3577,Z7233,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R Z7592 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z905 84),Z4647,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1952,(R Z5456 u91 91),Z1952,Z1952⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6751,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z297,Z4209,Z7782,Z297⟩,⟨(R u7 Z1137 7),(R Z4961 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2131,(R Z5571 u93 93),Z2131,Z2131⟩,⟨(R u108 Z3103 108),Z6905,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4334 u91 91),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1364 u28 28),(R Z5216 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),Z5753,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,Z7054,Z3390,Z3390⟩⟩,⟨⟨Z705,Z4452,Z705,Z705⟩,⟨(R u65 Z1704 65),(R Z5332 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6018,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3620,Z7266,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3939,Z7653,(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),Z4675,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1990 7),(R Z5479 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6772,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4248,(R Z7852 u116 116),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z4984,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2210 u44 44),Z5611,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3254,Z6950,Z3254,Z3254⟩⟩,⟨⟨(R u12 Z496 12),(R Z4366 u91 91),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u126 Z1542 126),Z5241,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2408,Z5782,Z2408,Z2408⟩,⟨Z3470,Z7122,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z751 71),Z4535,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1752 100),Z5365,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2613,Z6186,Z2613,Z2613⟩,⟨Z3692,Z7323,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4072,(R Z7703 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u53 53),Z4732,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2030,(R Z5508 u91 91),Z2030,Z2030⟩,⟨(R u121 Z2957 121),(R Z6839 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4280,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5022,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2235,Z5636,Z2235,Z2235⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6983,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z609,(R Z4394 u93 93),Z609,Z609⟩,⟨Z1578,Z5275,Z1578,Z1578⟩,⟨Z2437,Z5818,Z2437,Z2437⟩,⟨Z3525,Z7182,Z3525,Z3525⟩⟩,⟨⟨(R u1 Z814 1),Z4582,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1799 100),Z5392,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2657,(R Z6534 u28 28),Z2657,Z2657⟩,⟨Z3750,Z7378,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,Z7551,(R u1 Z16 1)⟩,⟨Z883,Z4622,Z883,Z883⟩,⟨(R u117 Z1905 117),(R (R Z5429 u91 91) u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6728,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z270,Z4115,(R Z7753 u28 28),Z270⟩,⟨Z1113,Z4945,Z1113,Z1113⟩,⟨(R u57 Z2097 57),(R Z5549 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3045 121),Z6890,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4312,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,Z5198,Z1328,Z1328⟩,⟨(R Z2321 u61 61),Z5726,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3359,Z7037,Z3359,Z3359⟩⟩,⟨⟨Z683,Z4435,Z683,Z683⟩,⟨(R u1 Z1666 1),(R (R Z5313 u91 91) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2486 108),Z5958,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3593,Z7243,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,Z7598,(R u65 Z33 65)⟩,⟨Z915,Z4651,Z915,Z915⟩,⟨Z1963,(R Z5462 u91 91),Z1963,Z1963⟩,⟨(R u120 Z2859 120),Z6755,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4216,Z7818,(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R Z4968 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5580 u93 93),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3202 126),Z6912,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z476,(R Z4340 u91 91),Z476,Z476⟩,⟨Z1433,(R Z5224 u93 93),Z1433,Z1433⟩,⟨(R u126 Z2386 126),Z5760,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,(R Z7058 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4466,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1730,(R Z5339 u93 93),Z1730,Z1730⟩,⟨(R u54 Z2566 54),Z6074,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3644,Z7275,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,Z7667,(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),Z4688,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1996 7),(R Z5483 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z6797,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4258 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1196,Z5002,Z1196,Z1196⟩,⟨Z2215,Z5617,Z2215,Z2215⟩,⟨(R Z3259 u125 125),Z6962,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z519,(R Z4371 u93 93),Z519,Z519⟩,⟨(R Z1547 u93 93),Z5258,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2413,Z5794,Z2413,Z2413⟩,⟨Z3491,Z7138,Z3491,Z3491⟩⟩,⟨⟨(R u16 (R u12 Z765 12) 16),Z4550,(R u16 (R u12 Z765 12) 16),(R u16 (R u12 Z765 12) 16)⟩,⟨Z1756,Z5371,Z1756,Z1756⟩,⟨Z2620,(R Z6226 u116 116),Z2620,Z2620⟩,⟨Z3710,Z7338,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4084,Z7718,(R u100 (R u84 Z183 84) 100)⟩,⟨Z1076,Z4924,Z1076,Z1076⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z5513 u93 93),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6850,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4285,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),Z5029,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2271 108),Z5642,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3319,(R Z6995 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z625,(R Z4400 u93 93),Z625,Z625⟩,⟨(R (R Z1601 u91 91) u93 93),Z5280,(R (R Z1601 u91 91) u93 93),(R (R Z1601 u91 91) u93 93)⟩,⟨Z2441,Z5826,Z2441,Z2441⟩,⟨Z3547,Z7209,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z827 1),Z4587,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1848 100),Z5398,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2661 u116 116),(R (R Z6562 u28 28) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3757,Z7387,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,Z7569,(R u65 Z20 65)⟩,⟨(R Z888 u20 20),Z4626,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1924,(R Z5435 u91 91),Z1924,Z1924⟩,⟨Z2825,Z6737,Z2825,Z2825⟩⟩,⟨⟨Z289,Z4120,(R (R Z7761 u28 28) u116 116),Z289⟩,⟨(R Z1124 u118 118),Z4951,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2115 121),(R Z5554 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3056 121),Z6894,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4318 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,Z5206,Z1339,Z1339⟩,⟨Z2334,Z5733,Z2334,Z2334⟩,⟨Z3376,Z7042,Z3376,Z3376⟩⟩,⟨⟨Z695,Z4441,Z695,Z695⟩,⟨(R u1 Z1675 1),(R Z5318 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,Z5978,Z2507,Z2507⟩,⟨Z3609,(R Z7251 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,Z7618,(R u1 Z37 1)⟩,⟨(R Z938 u20 20),Z4656,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1974 u118 118),(R Z5467 u91 91),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u117 Z2864 117),Z6759,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z310 7),Z4226,Z7826,(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),(R Z4972 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2175 108),Z5601,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3209 126),Z6920,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z486,(R Z4347 u91 91),Z486,Z486⟩,⟨Z1461,(R Z5229 u93 93),Z1461,Z1461⟩,⟨(R u126 Z2393 126),Z5766,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3445,Z7083,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),Z4518,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1739 100),Z5344,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u54 Z2573 54),Z6118,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3651,Z7280,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z87,Z4060,Z7673,Z87⟩,⟨(R (R u84 Z1019 84) u116 116),Z4702,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2012 71),(R Z5489 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),(R Z6808 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4263,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1212 120),Z5007,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 Z2221 108),Z5623,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 Z3291 126),(R Z6969 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4384 u93 93),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1559,Z5262,Z1559,Z1559⟩,⟨Z2425,Z5801,Z2425,Z2425⟩,⟨Z3503,Z7157,Z3503,Z3503⟩⟩,⟨⟨(R u16 Z772 16),Z4558,(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1779,Z5380,Z1779,Z1779⟩,⟨Z2632,Z6414,Z2632,Z2632⟩,⟨Z3718,Z7347,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4090,(R Z7734 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z4929,Z1082,Z1082⟩,⟨(R u100 Z2067 100),(R Z5519 u93 93),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6863,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4289,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),Z5036,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5708,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3325,Z7006,Z3325,Z3325⟩⟩,⟨⟨Z638,(R Z4414 u93 93),Z638,Z638⟩,⟨(R (R Z1605 u91 91) u93 93),Z5286,(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨Z2448,Z5837,Z2448,Z2448⟩,⟨Z3564,Z7218,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),Z4594,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5406,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2665,Z6590,Z2665,Z2665⟩,⟨Z3762,Z7503,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R (R Z7529 u28 28) u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z4603,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R (R Z5418 u91 91) u93 93),Z1871,Z1871⟩,⟨(R u117 Z2758 117),Z6634,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4096,(R Z7742 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1097 u30 30),Z4936,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u100 Z2074 100),(R Z5535 u93 93),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3022 57),Z6873,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4295,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5045,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2295,Z5715,Z2295,Z2295⟩,⟨Z3339,(R Z7020 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z651 u93 93),(R Z4420 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1637,Z5296,Z1637,Z1637⟩,⟨Z2453,Z5846,Z2453,Z2453⟩,⟨Z3572,(R Z7225 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R Z7589 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z902 84),Z4643,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1937,(R Z5442 u91 91),Z1937,Z1937⟩,⟨(R Z2850 u56 56),Z6745,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z294,(R Z4199 u93 93),Z7776,Z294⟩,⟨Z1129,(R Z4958 u91 91),Z1129,Z1129⟩,⟨(R u121 Z2125 121),(R Z5566 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6900,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4327 u91 91),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1360,(R Z5212 u91 91),Z1360,Z1360⟩,⟨(R Z2345 u125 125),Z5745,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3385,Z7048,Z3385,Z3385⟩⟩,⟨⟨(R Z702 u80 80),Z4448,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1700 65),(R Z5326 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z6002,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,Z7259,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3899,(R Z7645 u28 28),(R u1 Z42 1)⟩,⟨(R Z969 u91 91),Z4670,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1984 7),(R Z5474 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2914 120),Z6767,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4235,Z7836,(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z4981,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2202,Z5608,Z2202,Z2202⟩,⟨(R (R Z3233 u61 61) u64 64),Z6929,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z491,(R Z4362 u91 91),Z491,Z491⟩,⟨(R (R Z1472 u30 30) u61 61),Z5238,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2404,Z5777,Z2404,Z2404⟩,⟨Z3454,Z7101,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z746 71),Z4527,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1749 100),Z5351,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6162 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3689,(R Z7292 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4068 u93 93),(R Z7691 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,Z4708,Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R Z5498 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),Z6823,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4276,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,Z5016,Z1222,Z1222⟩,⟨Z2226,Z5631,Z2226,Z2226⟩,⟨(R u126 Z3302 126),Z6979,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R Z4391 u93 93),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1572,Z5269,Z1572,Z1572⟩,⟨Z2431,Z5810,Z2431,Z2431⟩,⟨Z3521,(R Z7178 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z4568,(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1791,Z5389,Z1791,Z1791⟩,⟨Z2652,Z6506,Z2652,Z2652⟩,⟨Z3737,Z7364,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3818,Z7546,(R u1 Z13 1)⟩,⟨Z871,Z4619,Z871,Z871⟩,⟨Z1899,(R (R Z5424 u91 91) u93 93),Z1899,Z1899⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6722,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z267,Z4103,(R Z7749 u28 28),Z267⟩,⟨Z1107,Z4941,Z1107,Z1107⟩,⟨(R u57 Z2086 57),(R Z5541 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z6887,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4308,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,Z5056,Z1317,Z1317⟩,⟨(R (R Z2318 u46 46) u61 61),Z5723,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,Z7026,Z3353,Z3353⟩⟩,⟨⟨Z657,Z4431,Z657,Z657⟩,⟨(R Z1658 u80 80),Z5305,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u108 Z2481 108),Z5862,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3579,Z7235,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R Z7594 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z906 84),Z4648,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1954,(R Z5457 u91 91),Z1954,Z1954⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6752,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z298,Z4210,Z7784,Z298⟩,⟨(R u7 Z1139 7),(R Z4964 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z5575 u93 93),Z2136,Z2136⟩,⟨(R u108 Z3107 108),Z6908,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z459,(R Z4336 u91 91),Z459,Z459⟩,⟨(R Z1365 u28 28),(R Z5220 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2380 126),Z5754,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3424,Z7055,Z3424,Z3424⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4462,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1706,(R Z5333 u93 93),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6022 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3635,Z7267,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3947,Z7654,(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),Z4685,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1992 7),(R Z5480 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6773,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4254 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z4985,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2212 u44 44),Z5612,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3255,Z6953,Z3255,Z3255⟩⟩,⟨⟨(R u12 Z499 12),(R Z4367 u91 91),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u126 Z1544 126),Z5242,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2409,Z5788,Z2409,Z2409⟩,⟨Z3472,(R Z7128 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z754 u80 80),Z4546,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1753 100),Z5366,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2616,(R Z6194 u28 28),Z2616,Z2616⟩,⟨Z3696,Z7326,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4079,Z7712,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1053 117),Z4921,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2052 u36 36),(R Z5510 u93 93),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2961 121),(R Z6842 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4282,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5023,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2241,Z5637,Z2241,Z2241⟩,⟨(R u126 Z3306 126),Z6986,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z620,(R Z4395 u93 93),Z620,Z620⟩,⟨Z1588,Z5276,Z1588,Z1588⟩,⟨Z2438,Z5821,Z2438,Z2438⟩,⟨Z3531,Z7185,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z817 1),Z4583,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1817,Z5395,Z1817,Z1817⟩,⟨Z2658,(R Z6538 u28 28),Z2658,Z2658⟩,⟨Z3752,Z7383,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,Z7552,(R u1 Z17 1)⟩,⟨Z884,Z4623,Z884,Z884⟩,⟨(R u117 Z1911 117),(R Z5432 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6731,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z271,Z4116,(R Z7754 u28 28),Z271⟩,⟨Z1114,Z4946,Z1114,Z1114⟩,⟨(R u57 Z2099 57),(R Z5550 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3046 121),(R Z6891 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4314 u91 91) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1331,Z5200,Z1331,Z1331⟩,⟨Z2323,Z5730,Z2323,Z2323⟩,⟨Z3372,Z7039,Z3372,Z3372⟩⟩,⟨⟨Z685,Z4436,Z685,Z685⟩,⟨(R u1 Z1669 1),(R Z5314 u91 91),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u108 Z2491 108),Z5962,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3595,(R Z7248 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,Z7599,(R u65 Z34 65)⟩,⟨Z917,Z4652,Z917,Z917⟩,⟨Z1965,(R Z5463 u91 91),Z1965,Z1965⟩,⟨(R u120 Z2860 120),Z6756,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4217,Z7820,(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R Z4969 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5586 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3203 126),(R Z6915 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z483,(R Z4341 u91 91),Z483,Z483⟩,⟨(R u84 Z1435 84),(R Z5225 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2388 126),Z5761,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3433,Z7059,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z716 7),Z4467,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1734 u36 36),Z5341,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u54 Z2567 54),Z6078,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3645,(R Z7276 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,Z7668,(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),Z4690,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1997 7),(R Z5486 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z6800,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4259 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1203 u20 20),Z5004,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2217 108),Z5618,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3260 u125 125),Z6964,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z532,(R Z4372 u93 93),Z532,Z532⟩,⟨Z1553,Z5259,Z1553,Z1553⟩,⟨Z2418,Z5796,Z2418,Z2418⟩,⟨Z3498,Z7139,Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),Z4551,(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨Z1757,Z5372,Z1757,Z1757⟩,⟨Z2623,(R Z6362 u28 28),Z2623,Z2623⟩,⟨Z3713,Z7340,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4086,Z7720,(R u100 (R u84 Z186 84) 100)⟩,⟨Z1077,Z4926,Z1077,Z1077⟩,⟨(R u100 Z2057 100),(R Z5514 u93 93),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6853,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4286,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),Z5030,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5645,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3321,Z7001,Z3321,Z3321⟩⟩,⟨⟨Z626,(R Z4402 u93 93),Z626,Z626⟩,⟨(R (R Z1602 u91 91) u93 93),Z5283,(R (R Z1602 u91 91) u93 93),(R (R Z1602 u91 91) u93 93)⟩,⟨Z2443,Z5827,Z2443,Z2443⟩,⟨Z3548,Z7210,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z830 1),Z4590,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5401,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R Z2662 u116 116),Z6570,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3758,(R Z7491 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,Z7572,(R u65 Z21 65)⟩,⟨(R u84 Z892 84),Z4627,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1925,(R Z5436 u91 91),Z1925,Z1925⟩,⟨Z2842,(R Z6738 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z290,Z4191,(R Z7762 u28 28),Z290⟩,⟨(R Z1125 u118 118),(R (R Z4952 u91 91) u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2117 121),(R Z5558 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z6895,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4319 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1340,Z5207,Z1340,Z1340⟩,⟨Z2336,Z5736,Z2336,Z2336⟩,⟨Z3378,(R Z7043 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z696,Z4442,Z696,Z696⟩,⟨(R u65 Z1689 65),(R Z5319 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z5986,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,(R Z7252 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,Z7620,(R u1 Z38 1)⟩,⟨(R Z940 u20 20),Z4665,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1975 u118 118),(R Z5468 u91 91),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u117 Z2865 117),Z6761,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z315 7),Z4227,(R Z7830 u116 116),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z4973 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2177 108),Z5602,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6922 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4348 u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1464,(R Z5233 u93 93),Z1464,Z1464⟩,⟨(R u126 Z2394 126),Z5768,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3446,Z7084,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),Z4520,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1740 100),Z5345,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2576,(R Z6130 u28 28),Z2576,Z2576⟩,⟨Z3663,(R Z7281 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,(R Z4062 u91 91),Z7675,Z88⟩,⟨(R (R u84 Z1020 84) u116 116),Z4703,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2013 71),(R Z5492 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),Z6809,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4264,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5010,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u108 Z2222 108),Z5624,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6970,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4386 u93 93),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1560,Z5263,Z1560,Z1560⟩,⟨Z2426,Z5802,Z2426,Z2426⟩,⟨Z3505,Z7158,Z3505,Z3505⟩⟩,⟨⟨(R u16 Z773 16),Z4559,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1782,Z5382,Z1782,Z1782⟩,⟨Z2634,Z6466,Z2634,Z2634⟩,⟨Z3719,(R Z7356 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4091,(R Z7735 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u54 Z1083 54),Z4930,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u120 (R u100 Z2068 100) 120),(R Z5520 u93 93),(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨Z3018,Z6866,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z367 71),Z4290,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1282 u91 91) u93 93),Z5037,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R u108 Z2280 108),Z5709,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3326,(R Z7007 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z646 u93 93),(R Z4415 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1606,Z5287,Z1606,Z1606⟩,⟨Z2449,Z5838,Z2449,Z2449⟩,⟨Z3566,Z7220,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z847 65),Z4595,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1857 100),Z5407,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2668,(R Z6594 u116 116),Z2668,Z2668⟩,⟨Z3763,Z7506,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3795,Z7532,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z4614,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R (R Z5420 u91 91) u93 93),Z1893,Z1893⟩,⟨(R u117 Z2761 117),Z6713,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4099,(R Z7743 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R Z4937 u91 91),Z1103,Z1103⟩,⟨(R u120 (R u100 Z2075 100) 120),(R Z5536 u93 93),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u57 Z3029 57),Z6882,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4296,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5046,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2308,Z5716,Z2308,Z2308⟩,⟨Z3341,Z7021,Z3341,Z3341⟩⟩,⟨⟨Z652,Z4426,Z652,Z652⟩,⟨Z1639,Z5297,Z1639,Z1639⟩,⟨Z2454,Z5852,Z2454,Z2454⟩,⟨Z3574,Z7231,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,(R Z7590 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z903 84),Z4644,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u54 Z1940 54),(R Z5454 u91 91),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R Z2851 u53 53),(R Z6746 u116 116),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z295,(R Z4200 u93 93),Z7777,Z295⟩,⟨(R u7 Z1132 7),(R Z4959 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z5567 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6901,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4328 u91 91),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1362 u28 28),(R Z5214 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2346 u125 125),Z5746,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3386,Z7050,Z3386,Z3386⟩⟩,⟨⟨Z703,Z4450,Z703,Z703⟩,⟨(R u65 Z1701 65),(R Z5327 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z6006,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,Z7262,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3911,(R Z7646 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z998 84),Z4671,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1986 7),(R Z5475 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2924 120),Z6768,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4246,Z7841,(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z4982,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2204,Z5609,Z2204,Z2204⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6930 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4363 u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u126 Z1539 126),Z5239,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2406,Z5778,Z2406,Z2406⟩,⟨Z3456,Z7107,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z748 71),Z4531,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1750 100),Z5363,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2611 u118 118),Z6170,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3690,Z7314,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4070,(R (R Z7695 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1046 u53 53),Z4730,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2022 71),(R Z5501 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z6826,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4278,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1223 120),Z5019,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2233,Z5632,Z2233,Z2233⟩,⟨(R u126 Z3303 126),(R Z6980 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z4392 u93 93),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨Z1574,Z5270,Z1574,Z1574⟩,⟨Z2433,Z5816,Z2433,Z2433⟩,⟨Z3522,Z7179,Z3522,Z3522⟩⟩,⟨⟨(R u16 Z778 16),Z4570,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u100 Z1794 100),Z5390,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2655,Z6510,Z2655,Z2655⟩,⟨Z3739,Z7367,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3821,Z7547,(R u1 Z14 1)⟩,⟨Z873,Z4620,Z873,Z873⟩,⟨(R u117 Z1900 117),(R (R Z5425 u91 91) u93 93),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6724,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z268,Z4104,(R Z7751 u28 28),Z268⟩,⟨Z1108,Z4943,Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z5544 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z6888,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4310,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1320,Z5195,Z1320,Z1320⟩,⟨(R (R Z2319 u46 46) u61 61),Z5724,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3355,Z7035,Z3355,Z3355⟩⟩,⟨⟨(R u16 Z663 16),Z4432,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1659,Z5306,Z1659,Z1659⟩,⟨Z2482,Z5868,Z2482,Z2482⟩,⟨Z3589,Z7241,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R (R Z7595 u28 28) u116 116),(R u65 Z31 65)⟩,⟨Z908,Z4649,Z908,Z908⟩,⟨Z1955,(R Z5458 u91 91),Z1955,Z1955⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6753,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z302 7),Z4211,(R Z7785 u116 116),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R Z4965 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5576 u93 93),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R Z3119 u116 116),Z6910,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z472,(R Z4338 u91 91),Z472,Z472⟩,⟨(R Z1366 u28 28),(R Z5221 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2382 126),Z5756,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,Z7056,Z3425,Z3425⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4463,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1712,(R Z5334 u93 93),Z1712,Z1712⟩,⟨Z2560,Z6030,Z2560,Z2560⟩,⟨Z3641,Z7272,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3955,(R Z7658 u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),Z4686,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1993 7),(R Z5481 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6774,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4255 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,Z4989,Z1182,Z1182⟩,⟨(R Z2213 u44 44),Z5615,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3257,Z6959,Z3257,Z3257⟩⟩,⟨⟨(R u12 Z503 12),(R Z4368 u91 91),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u126 Z1545 126),Z5245,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2411,Z5790,Z2411,Z2411⟩,⟨Z3488,(R Z7131 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u16 Z761 16),Z4547,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R u100 Z1754 100),Z5367,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2617,Z6206,Z2617,Z2617⟩,⟨Z3707,Z7336,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,Z4082,Z7713,Z141⟩,⟨(R u117 Z1056 117),(R Z4922 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5511 u93 93),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u121 Z2962 121),(R Z6845 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4283,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u120 Z1228 120),Z5024,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 Z2269 108),Z5638,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3317,(R Z6993 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z621,(R Z4396 u93 93),Z621,Z621⟩,⟨Z1589,Z5277,Z1589,Z1589⟩,⟨Z2439,Z5822,Z2439,Z2439⟩,⟨Z3545,Z7202,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z823 1),Z4584,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1845 100),Z5396,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2659,(R Z6542 u28 28),Z2659,Z2659⟩,⟨Z3754,Z7385,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,Z7554,(R u1 Z18 1)⟩,⟨(R Z885 u20 20),Z4624,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u117 Z1914 117),(R Z5433 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6732,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z287,Z4118,(R Z7756 u28 28),Z287⟩,⟨Z1116,Z4947,Z1116,Z1116⟩,⟨(R u57 Z2100 57),(R Z5552 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3047 121),Z6892,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4315 u91 91) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1336,Z5201,Z1336,Z1336⟩,⟨Z2330,Z5731,Z2330,Z2330⟩,⟨Z3373,Z7040,Z3373,Z3373⟩⟩,⟨⟨Z686,Z4438,Z686,Z686⟩,⟨(R u1 Z1672 1),(R Z5316 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2497 108),Z5966,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3596,(R Z7249 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z7612,Z35⟩,⟨Z932,Z4654,Z932,Z932⟩,⟨(R Z1971 u118 118),(R Z5465 u91 91),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u117 Z2862 117),Z6757,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z308 7),Z4220,Z7822,(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),(R Z4970 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5598,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6916,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z484,(R Z4342 u91 91),Z484,Z484⟩,⟨(R u84 Z1438 84),(R Z5227 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2390 126),Z5762,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3437,Z7061,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z719 7),Z4468,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1735 u36 36),Z5342,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2570,Z6102,Z2570,Z2570⟩,⟨Z3647,Z7277,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4058,(R Z7671 u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z1013 84),Z4691,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2007 71),(R Z5487 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),Z6803,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4260 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5005,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2219 108),Z5619,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3261 u125 125),Z6965,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4379 u93 93),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1554,Z5260,Z1554,Z1554⟩,⟨Z2420,Z5797,Z2420,Z2420⟩,⟨Z3500,Z7152,Z3500,Z3500⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),Z4554,(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1763,Z5375,Z1763,Z1763⟩,⟨Z2626,(R Z6394 u116 116),Z2626,Z2626⟩,⟨Z3715,(R Z7341 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z194,Z4087,(R Z7721 u116 116),Z194⟩,⟨Z1079,Z4927,Z1079,Z1079⟩,⟨(R u120 (R u100 Z2062 100) 120),(R Z5515 u93 93),(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6856,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4287,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5031,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2274 108),Z5646,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3322,Z7002,Z3322,Z3322⟩⟩,⟨⟨Z629,(R Z4403 u93 93),Z629,Z629⟩,⟨(R Z1603 u93 93),Z5284,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2444,Z5830,Z2444,Z2444⟩,⟨Z3550,(R Z7213 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),Z4591,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1851 100),Z5402,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2663 u116 116),Z6574,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3759,Z7492,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R Z7578 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),Z4630,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1928,(R Z5437 u91 91),Z1928,Z1928⟩,⟨Z2843,Z6739,Z2843,Z2843⟩⟩,⟨⟨Z291,Z4192,(R (R Z7766 u28 28) u116 116),Z291⟩,⟨(R Z1126 u118 118),(R Z4953 u91 91),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2119 121),(R Z5559 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3069 u91 91),Z6896,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨Z436,(R Z4320 u91 91),Z436,Z436⟩,⟨Z1352,(R (R Z5208 u91 91) u93 93),Z1352,Z1352⟩,⟨Z2339,Z5737,Z2339,Z2339⟩,⟨Z3380,Z7044,Z3380,Z3380⟩⟩,⟨⟨(R Z699 u80 80),Z4443,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1692 65),(R Z5320 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2516 57),(R Z5990 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3611,(R Z7254 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,Z7624,(R u1 Z39 1)⟩,⟨(R Z942 u20 20),Z4666,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1976 u118 118),(R Z5471 u91 91),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u117 Z2866 117),(R Z6762 u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4228,Z7831,(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R Z4974 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2187,Z5603,Z2187,Z2187⟩,⟨Z3211,Z6923,Z3211,Z3211⟩⟩,⟨⟨(R Z488 u76 76),(R Z4350 u91 91),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5234 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,Z5769,Z2401,Z2401⟩,⟨Z3447,Z7089,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z725 7),Z4521,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1741 100),Z5346,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u54 Z2579 54),Z6134,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3666,Z7282,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4063 u91 91),(R Z7676 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4704,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2016 71),(R Z5493 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6812,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z334,Z4271,Z334,Z334⟩,⟨(R u120 Z1217 120),Z5011,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 Z2223 108),Z5625,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u126 Z3293 126),Z6973,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R Z4387 u93 93),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1564,Z5266,Z1564,Z1564⟩,⟨Z2427,Z5805,Z2427,Z2427⟩,⟨Z3506,Z7160,Z3506,Z3506⟩⟩,⟨⟨(R u16 Z774 16),Z4562,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R Z1787 u36 36),Z5383,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2635,Z6470,Z2635,Z2635⟩,⟨Z3722,(R Z7359 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4092,(R Z7736 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u54 Z1086 54),Z4931,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u120 Z2070 120),(R Z5532 u93 93),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3019 57),Z6869,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4291,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1288,Z5040,Z1288,Z1288⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5710,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3327,Z7016,Z3327,Z3327⟩⟩,⟨⟨Z647,(R Z4416 u93 93),Z647,Z647⟩,⟨(R u16 Z1614 16),Z5290,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2450,Z5841,Z2450,Z2450⟩,⟨Z3568,Z7221,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z849 65),Z4596,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5410,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z6602,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,⟨Z3776,Z7513,Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31078 ok31078)
