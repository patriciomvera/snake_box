import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s17871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14631010404) (lf 57349) (lf 57349)) (node (lf 10847144907794593103878) (lf 82472499068936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 9076798001593970114710) (lf 3514795)) (node (node (lf 614411) (lf 126450951569452) (lf 614411) (lf 614411)) (node (lf 1387137825643986964) (lf 104463000387596) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 56631493189671) (lf 98966516588596)) (node (node (lf 3556941843) (lf 900819988549009462) (lf 3556941843) (lf 3556941843)) (node (lf 14161600707) (lf 6493992588950267789338) (lf 14161600707) (lf 14161600707)) (lf 16712130775) (lf 1117002667811340360)) (node (node (lf 87971467575436) (lf 123158724952136) (lf 87971467575436) (lf 87971467575436)) (node (lf 114362766885004) (lf 8191291226307494019142) (lf 114362766885004) (lf 114362766885004)) (lf 3211559) (lf 864774698050256920))) (node (node (node (lf 1204359) (lf 119858847449132) (lf 1204359) (lf 1204359)) (node (lf 11476942986) (lf 8191102041038283653128) (lf 11476942986) (lf 11476942986)) (lf 119311441666201) (lf 3457393)) (node (node (lf 1187979) (lf 7896071253637961613364) (lf 1187979) (lf 1187979)) (node (lf 16711688375) (lf 6493992585651732906004) (lf 16711688375) (lf 16711688375)) (lf 1630363545429098570) (lf 98959536521227)) (node (node (lf 47830836387863) (lf 100063075139638) (lf 47830836387863) (lf 47830836387863)) (node (lf 56630687948871) (lf 8191246169420499304480) (lf 56630687948871) (lf 56630687948871)) (lf 210014103650366) (lf 7517061127)) (node (node (lf 14966579355) (lf 1035945569153761366) (lf 14966579355) (lf 14966579355)) (lf 1712209) (lf 3391797) (lf 119856968794136))) (node (node (node (lf 4630618117) (lf 900825483422728236) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 8781532959386884407304) (lf 7449468967) (lf 7449468967)) (lf 1576312102153994270) (lf 3416479)) (node (node (lf 2214731789) (lf 963869283418030132) (lf 2214731789) (lf 2214731789)) (node (lf 172626681348122) (lf 7305604289999667413014) (lf 172626681348122) (lf 172626681348122)) (lf 16040902830) (lf 123157382332427)) (node (node (lf 48929945346069) (lf 1008923977160769600) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933703852103) (lf 7969849215037097885734) (lf 48933703852103) (lf 48933703852103)) (lf 3326217) (lf 864774695634173976)) (node (node (lf 8265006124671624741008) (lf 136354475212906) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 679955) (lf 3375425) (lf 10469802028))) (node (node (node (lf 581639) (lf 117654455762988) (lf 581639) (lf 581639)) (node (lf 11215908654132681342992) (lf 6493947545257412608012) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 123709555343520) (lf 810731504870522904)) (node (node (lf 1812111379) (lf 1116991671688314932) (lf 1812111379) (lf 1812111379)) (node (lf 175926223028272) (lf 7969786155846221561878) (lf 175926223028272) (lf 175926223028272)) (lf 2023603) (lf 1116992772206690358)) (node (node (lf 10805780617) (lf 105560633278528) (lf 10805780617) (lf 10805780617)) (node (lf 972888033719779464) (lf 104465416306736) (lf 972888033719779464) (lf 972888033719779464)) (lf 3408153) (lf 8486313005409049673752)) (node (node (lf 1351717) (lf 7231754255613330292744) (lf 1351717) (lf 1351717)) (lf 48934106488855) (lf 3342673) (lf 100066028027958)))) (node (node (node (node (lf 548869) (lf 136354072854648) (lf 548869) (lf 548869)) (node (lf 1368229) (lf 8191075019440519381000) (lf 1368229) (lf 1368229)) (lf 5973401625) (lf 3457381)) (node (node (lf 1663115) (lf 136347495825452) (lf 1663115) (lf 1663115)) (node (lf 12148056213) (lf 5903633724897170210836) (lf 12148056213) (lf 12148056213)) (lf 13208400242012121219110) (lf 100066028249142)) (node (node (lf 99516339626131) (lf 963870383332311094) (lf 99516339626131) (lf 99516339626131)) (node (lf 6778560579) (lf 7674593220167616217120) (lf 6778560579) (lf 6778560579)) (lf 16577650871) (lf 1035945571099918422)) (node (node (lf 2214846487) (lf 109958277136456) (lf 2214846487) (lf 2214846487)) (node (lf 7449747535) (lf 130855172161606) (lf 7449747535) (lf 7449747535)) (lf 3195179) (lf 9150449835259330035736))) (node (node (node (lf 1335435) (lf 98963563118636) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 93467615510536) (lf 26941055082509) (lf 26941055082509)) (lf 1117015867454570696) (lf 3424627)) (node (node (lf 1695889) (lf 8486367063997741006900) (lf 1695889) (lf 1695889)) (node (lf 1581237) (lf 7969759133148945661972) (lf 1581237) (lf 1581237)) (lf 1957999) (lf 14630092807)) (node (node (lf 84023517438318590189256710) (lf 9150620988537844842550) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 127007083520195) (lf 130852622024736) (lf 127007083520195) (lf 127007083520195)) (lf 3227907) (lf 136348770959466)) (node (node (lf 35736342700049) (lf 15034171498) (lf 35736342700049) (lf 35736342700049)) (lf 1513271052884049936) (lf 3522869) (lf 83569998069784))) (node (node (node (lf 9463472261) (lf 105559827677228) (lf 9463472261) (lf 9463472261)) (node (lf 16040468655) (lf 111059801817096) (lf 16040468655) (lf 16040468655)) (lf 123710025162959) (lf 3441023)) (node (node (lf 5435957257) (lf 119858847940660) (lf 5435957257) (lf 5435957257)) (node (lf 532543) (lf 87970996813846) (lf 532543) (lf 532543)) (lf 202317723713616) (lf 98963563118599)) (node (node (lf 18143619751945) (lf 963875880890449984) (lf 18143619751945) (lf 18143619751945)) (node (lf 44535120437257) (lf 8191246172719034187814) (lf 44535120437257) (lf 44535120437257)) (lf 3162383) (lf 123155503218712)) (node (node (lf 3422855203) (lf 136347495776356) (lf 3422855203) (lf 3422855203)) (lf 14430134419) (lf 3522881) (lf 819754098697355316))) (node (node (node (lf 1630343) (lf 15034171436) (lf 1630343) (lf 1630343)) (node (lf 105564995960976) (lf 7010501415318493364236) (lf 105564995960976) (lf 105564995960976)) (lf 6778806339) (lf 119856969080856)) (node (node (lf 5570224147) (lf 981890284097372214) (lf 5570224147) (lf 5570224147)) (node (lf 12953575585) (lf 7674728322658879438870) (lf 12953575585) (lf 12953575585)) (lf 135255098540210) (lf 123158188318784)) (node (node (lf 1269787) (lf 105560633327680) (lf 1269787) (lf 1269787)) (node (lf 1486230763019452426) (lf 107764890763326) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 3195163) (lf 7084369463003828371480)) (node (node (lf 55528357404677) (lf 5903624711100845686792) (lf 55528357404677) (lf 55528357404677)) (lf 103367511432038939215151126) (lf 3490133) (lf 105563586117696)))) (node (node (node (node (lf 286739) (lf 1117019161895043174) (lf 286739) (lf 286739)) (node (lf 1351817) (lf 7010501413119470108680) (lf 1351817) (lf 1351817)) (lf 8120901705) (lf 3359083)) (node (node (lf 9887652990688889487364) (lf 981884786404933684) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638307581975) (lf 7305586274501646270484) (lf 34638307581975) (lf 34638307581975)) (lf 135805726941383) (lf 14631010311)) (node (node (lf 702645114753925252) (lf 1035947773277290550) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 13490495621) (lf 96767761055776) (lf 13490495621) (lf 13490495621)) (lf 206716307161176) (lf 14630649867)) (node (node (lf 6375596059) (lf 1117002666804592712) (lf 6375596059) (lf 6375596059)) (node (lf 7449862223) (lf 130856380121176) (lf 7449862223) (lf 7449862223)) (lf 3440941) (lf 900803495471939608))) (node (node (node (lf 1597603) (lf 963870381587218476) (lf 1597603) (lf 1597603)) (node (lf 1351106279510409228) (lf 7969786148149640167432) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 122610245066907) (lf 3408249)) (node (node (lf 1302663) (lf 7896107282434980642868) (lf 1302663) (lf 1302663)) (node (lf 1581209) (lf 7674701299961603538964) (lf 1581209) (lf 1581209)) (lf 7584210991) (lf 136348502523948)) (node (node (lf 6715326495144419672198) (lf 7896107289032050409536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7896134315035445444742) (lf 7010555471708161441828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 3482023) (lf 85772107874328)) (node (node (lf 106113677893785) (lf 14630649962) (lf 106113677893785) (lf 106113677893785)) (lf 15101206729) (lf 3473719) (lf 83570400772120))) (node (node (node (lf 13221601413) (lf 963880277192015916) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 122054918258696) (lf 16040452263) (lf 16040452263)) (lf 123710025179345) (lf 83571943604235)) (node (node (lf 10805715085) (lf 1117015864970772532) (lf 10805715085) (lf 10805715085)) (node (lf 4228309039) (lf 90170020102166) (lf 4228309039) (lf 4228309039)) (lf 974931) (lf 1116991671687872523)) (node (node (lf 10330573011789929414664) (lf 119859653197888) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12101460473106039078920) (lf 7010555475006696325162) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 3293455) (lf 83570400264216)) (node (node (lf 3422904355) (lf 1117019159479058534) (lf 3422904355) (lf 3422904355)) (lf 680005) (lf 3293511) (lf 98966516351028))) (node (node (node (lf 79791760533807327459983364) (lf 136354072559660) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 450611) (lf 8191102043237306908684) (lf 450611) (lf 450611)) (lf 15504007331) (lf 1035911486239457304)) (node (node (lf 14161191059) (lf 864791191127326774) (lf 14161191059) (lf 14161191059)) (node (lf 5570601027) (lf 7674737329858134196246) (lf 5570601027) (lf 5570601027)) (lf 8121147447) (lf 105562176880704)) (node (node (lf 120407060603027) (lf 8486466154184659615816) (lf 120407060603027) (lf 120407060603027)) (node (lf 14027415749) (lf 118760007204926) (lf 14027415749) (lf 14027415749)) (lf 3178785) (lf 1008906382290108440)) (node (node (lf 12148056227) (lf 8191020976244990836744) (lf 12148056227) (lf 12148056227)) (lf 122610110881943) (lf 3424599) (lf 119860190478408)))) (node (node (node (node (lf 1138821) (lf 819754091852234796) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 7305658325498614562824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 123709622509769) (lf 3539307)) (node (node (lf 647185) (lf 819754095341912116) (lf 647185) (lf 647185)) (node (lf 9076653868811560468630) (lf 6272613642368306118676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1071983720075411622) (lf 10470121578)) (node (node (lf 1237015) (lf 123157517041718) (lf 1237015) (lf 1237015)) (node (lf 56629748359235) (lf 8191237162221244547104) (lf 56629748359235) (lf 56629748359235)) (lf 7449862207) (lf 136354475335800)) (node (node (lf 10805829783) (lf 1117015867252473942) (lf 10805829783) (lf 10805829783)) (lf 16040714443) (lf 3211569) (lf 963853889852588056))) (node (node (node (lf 2483101701) (lf 1035927976698888236) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 104462731952136) (lf 7449485359) (lf 7449485359)) (lf 120410617757850) (lf 3506553)) (node (node (lf 1695903) (lf 900818889037381684) (lf 1695903) (lf 1695903)) (node (lf 4228210715) (lf 108861583835156) (lf 4228210715) (lf 4228210715)) (lf 7449960495) (lf 900818890580885556)) (node (node (lf 7896026205551422750854) (lf 900825485704495168) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1646665) (lf 104464611000356) (lf 1646665) (lf 1646665)) (lf 3178761) (lf 85772108333080)) (node (node (lf 123708011454617) (lf 15033303140) (lf 123708011454617) (lf 123708011454617)) (lf 1008921229322158224) (lf 3440955) (lf 100066027552812))) (node (node (node (lf 1105927) (lf 109958276907052) (lf 1105927) (lf 1105927)) (node (lf 62126769446959) (lf 6272568601973985820684) (lf 62126769446959) (lf 62126769446959)) (lf 123709958062288) (lf 85772108619800)) (node (node (lf 14026940553) (lf 1035926877456089140) (lf 14026940553) (lf 14026940553)) (node (lf 105565935550622) (lf 91269531746326) (lf 105565935550622) (lf 105565935550622)) (lf 679987) (lf 123157517230134)) (node (node (lf 10805780631) (lf 123158188130368) (lf 10805780631) (lf 10805780631)) (node (lf 119310502109321) (lf 104465013653546) (lf 119310502109321) (lf 119310502109321)) (lf 3211543) (lf 7896017195049270280216)) (node (node (lf 11476983971) (lf 6051162634893771505672) (lf 11476983971) (lf 11476983971)) (lf 5973254165) (lf 3244363) (lf 119858982518838))) (node (node (node (lf 7379382255801213173892) (lf 136354475212844) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12148170899) (lf 7010555458514021908492) (lf 12148170899) (lf 12148170899)) (lf 1603336999258325028) (lf 83571944325144)) (node (node (lf 14161240211) (lf 981894682143948854) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 118757322850326) (lf 13356277955) (lf 13356277955)) (lf 7986798679) (lf 123158725189704)) (node (node (lf 86322065875085) (lf 119860190068808) (lf 86322065875085) (lf 86322065875085)) (node (lf 1712325) (lf 8191291225207982391364) (lf 1712325) (lf 1712325)) (lf 3178789) (lf 9150404799263056248856)) (node (node (lf 30239724199971) (lf 6124994647185017716744) (lf 30239724199971) (lf 30239724199971)) (lf 8191327264458147414166) (lf 3244383) (lf 1117002669220626504))))) (node (node (node (node (node (lf 90117) (lf 126458468204646) (lf 90117) (lf 90117)) (node (lf 15503515811) (lf 6125039683181291503624) (lf 15503515811) (lf 15503515811)) (lf 1777753) (lf 3375461)) (node (node (lf 1155211) (lf 1117019159478976556) (lf 1155211) (lf 1155211)) (node (lf 169328347742228) (lf 7674728317161321299980) (lf 169328347742228) (lf 169328347742228)) (lf 61029808136231) (lf 98966515908619)) (node (node (lf 1677893637) (lf 9150485880549023481910) (lf 1677893637) (lf 1677893637)) (node (lf 15235375299) (lf 6125057710773940551712) (lf 15235375299) (lf 15235375299)) (lf 16712130743) (lf 123159664713814)) (node (node (lf 86321998758028) (lf 123158725001288) (lf 86321998758028) (lf 86321998758028)) (node (lf 5436465227) (lf 114362497499206) (lf 5436465227) (lf 5436465227)) (lf 3227943) (lf 8486367048604578218008))) (node (node (node (lf 1335431) (lf 123157382332460) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 91268592222216) (lf 26941055131685) (lf 26941055131685)) (lf 136904298930377) (lf 3482023)) (node (node (lf 1187975) (lf 981890283963154484) (lf 1187975) (lf 1187975)) (node (lf 1499289) (lf 7305658332095684329492) (lf 1499289) (lf 1499289)) (lf 1630363545429098538) (lf 98965375057964)) (node (node (lf 47832447000599) (lf 1116992771199893558) (lf 47832447000599) (lf 47832447000599)) (node (lf 98530627489893313900199942) (lf 108862389141536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3162371) (lf 7517061131)) (node (node (lf 14966579351) (lf 117655261233238) (lf 14966579351) (lf 14966579351)) (lf 62127843434569) (lf 3424565) (lf 119856968843288))) (node (node (node (lf 2483200005) (lf 963875879145439276) (lf 2483200005) (lf 2483200005)) (node (lf 7449600047) (lf 7674737322161552801800) (lf 7449600047) (lf 7449600047)) (lf 123710025195735) (lf 3359103)) (node (node (lf 3288473613) (lf 963869283820683316) (lf 3288473613) (lf 3288473613)) (node (lf 1414164371210584090) (lf 6125039690877872898070) (lf 1414164371210584090) (lf 1414164371210584090)) (lf 16040706222) (lf 98962757812235)) (node (node (lf 18143619768329) (lf 963875880085143616) (lf 18143619768329) (lf 18143619768329)) (node (lf 44535120453641) (lf 104464745218086) (lf 44535120453641) (lf 44535120453641)) (lf 3178765) (lf 900803493190008856)) (node (node (lf 8265006124671490523280) (lf 126451354222692) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 5839151171) (lf 3408193) (lf 10469851180))) (node (node (node (lf 1122439) (lf 1035945568885194796) (lf 1122439) (lf 1122439)) (node (lf 11216124826914795126800) (lf 6493974566855176880140) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1859683) (lf 819738704125280280)) (node (node (lf 5570207763) (lf 1116991671688364084) (lf 5570207763) (lf 5570207763)) (node (lf 175926223028256) (lf 7969849206241004863510) (lf 175926223028256) (lf 175926223028256)) (lf 1859795) (lf 1116992771199516683)) (node (node (lf 119307817394313) (lf 1116998268758032448) (lf 119307817394313) (lf 119307817394313)) (node (lf 972891882211819656) (lf 7674728336952530599984) (lf 972891882211819656) (lf 972891882211819656)) (lf 3424537) (lf 810731502924365848)) (node (node (lf 55528357404707) (lf 8190984947447971807240) (lf 55528357404707) (lf 55528357404707)) (lf 52232641470487) (lf 3375445) (lf 119859653607488)))) (node (node (node (node (lf 286727) (lf 136354475507832) (lf 286727) (lf 286727)) (node (lf 1450151) (lf 87970057289736) (lf 1450151) (lf 1450151)) (lf 66526426882121) (lf 3539301)) (node (node (lf 1155085) (lf 7084369478396991160372) (lf 1155085) (lf 1155085)) (node (lf 99517749035156) (lf 6272568606372032331796) (lf 99517749035156) (lf 99517749035156)) (lf 13208400238163494748198) (lf 109961632866376)) (node (node (lf 99516339658901) (lf 9150548930943806783542) (lf 99516339658901) (lf 99516339658901)) (node (lf 6778593349) (lf 8191102054232423186464) (lf 6778593349) (lf 6778593349)) (lf 2039929) (lf 1117010364392734806)) (node (node (lf 6375612447) (lf 109958679789640) (lf 6375612447) (lf 6375612447)) (node (lf 5302214727) (lf 114362765934666) (lf 5302214727) (lf 5302214727)) (lf 3244331) (lf 7896107267041817853976))) (node (node (node (lf 1597579) (lf 1116991671687872556) (lf 1597579) (lf 1597579)) (node (lf 1351106279510458404) (lf 7010555456314998652936) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1117015867454570648) (lf 3539315)) (node (node (lf 1302667) (lf 864790091615698996) (lf 1302667) (lf 1302667)) (node (lf 12953493657) (lf 7010555462912068419604) (lf 12953493657) (lf 12953493657)) (lf 62129856929895) (lf 15033491500)) (node (node (lf 84023517546408279781031942) (lf 100063075188790) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 127007486189767) (lf 7010528450110397169700) (lf 127007486189767) (lf 127007486189767)) (lf 3318163) (lf 136348502524016)) (node (node (lf 1297054836638023696) (lf 14630600804) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 14027448521) (lf 3359031) (lf 83570400722968))) (node (node (node (lf 10000343173) (lf 105560230330412) (lf 10000343173) (lf 10000343173)) (node (lf 11745452199) (lf 114358336749576) (lf 11745452199) (lf 11745452199)) (lf 123710025162911) (lf 3473791)) (node (node (lf 3288604689) (lf 1117012566435889204) (lf 3288604689) (lf 3288604689)) (node (lf 35738356211743) (lf 6272631657866327261206) (lf 35738356211743) (lf 35738356211743)) (lf 202317723713584) (lf 98963563118603)) (node (node (lf 48929945329673) (lf 9150548936441364922432) (lf 48929945329673) (lf 48929945329673)) (node (lf 48933166948361) (lf 108862791794726) (lf 48933166948361) (lf 48933166948361)) (lf 3211535) (lf 83569594957848)) (node (node (lf 2886000675) (lf 136347495825508) (lf 2886000675) (lf 2886000675)) (lf 14698569923) (lf 3547567) (lf 864790094971142196))) (node (node (node (lf 1122313) (lf 14630551596) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 7969732107153134878732) (lf 1466419) (lf 1466419)) (lf 7181492323) (lf 123155503964184)) (node (node (lf 10134659219) (lf 1008911881861595190) (lf 10134659219) (lf 10134659219)) (node (lf 12953460897) (lf 8191237156723686408214) (lf 12953460897) (lf 12953460897)) (lf 991351) (lf 1035933476472012864)) (node (node (lf 1270031589404983306) (lf 1116998268758081600) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 14698537163) (lf 108864402407486) (lf 14698537163) (lf 14698537163)) (lf 3244315) (lf 7379517368183718068248)) (node (node (lf 55528894275589) (lf 6272559592575707807752) (lf 55528894275589) (lf 55528894275589)) (lf 103367511405016791359471638) (lf 3539285) (lf 105563586166848)))) (node (node (node (node (lf 548899) (lf 10469900394) (lf 548899) (lf 548899)) (node (lf 1450121) (lf 90169080578056) (lf 1450121) (lf 1450121)) (lf 5973286937) (lf 3391851)) (node (node (lf 10537246853) (lf 1008906384169156660) (lf 10537246853) (lf 10537246853)) (node (lf 11437512784544503578662) (lf 7969669061156398088212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 135805189808295) (lf 14631010443)) (node (node (lf 810733705035423890) (lf 119858982109238) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 109964384813188) (lf 104464342564896) (lf 109964384813188) (lf 109964384813188)) (lf 25233924184) (lf 15033491556)) (node (node (lf 4228112407) (lf 1117002666804641864) (lf 4228112407) (lf 4228112407)) (lf 14027448519) (lf 3457325) (lf 900803495874592792))) (node (node (node (lf 7158066364012550996100) (lf 119858981683244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 96766150443016) (lf 1433647) (lf 1433647)) (lf 122060489244874) (lf 3424633)) (node (node (lf 1433735) (lf 981894682009731124) (lf 1433735) (lf 1433735)) (node (lf 2040001) (lf 7969849205141493235732) (lf 2040001) (lf 2040001)) (lf 7449960551) (lf 136347495268363)) (node (node (lf 7895918115861830975622) (lf 981894682815037504) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8486430125394151096454) (lf 7969786163542802956324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3514795) (lf 819740904289386520)) (node (node (lf 123705863938201) (lf 136354072559722) (lf 123705863938201) (lf 123705863938201)) (lf 14027399313) (lf 3522871) (lf 1116976278525526040))) (node (node (node (lf 11074183301) (lf 119860189790252) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715651750) (lf 130851011411976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 123710025179297) (lf 10470088715)) (node (node (lf 11879456909) (lf 98963160858676) (lf 11879456909) (lf 11879456909)) (node (lf 4228309023) (lf 7305658333195195957270) (lf 4228309023) (lf 4228309023)) (lf 974899) (lf 864791193073483830)) (node (node (lf 10330573015638421454856) (lf 119859653247040) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 119310502125765) (lf 7969786166841337839658) (lf 119310502125765) (lf 119310502125765)) (lf 3326223) (lf 1116976278525018136)) (node (node (lf 11476967587) (lf 136347495825514) (lf 11476967587) (lf 11476967587)) (lf 679957) (lf 3342663) (lf 1116991674104348724))) (node (node (node (lf 9740205138888510980100) (lf 15033204780) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691405347) (lf 7010528436916257636364) (lf 3691405347) (lf 3691405347)) (lf 55531981545509) (lf 83569997447175)) (node (node (lf 10403111059) (lf 864791191529979958) (lf 10403111059) (lf 10403111059)) (node (lf 5033746499) (lf 8191246163922941165590) (lf 5033746499) (lf 5033746499)) (lf 974951) (lf 1116998269764829248)) (node (node (lf 711654513434574986) (lf 963880278534307912) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1712331) (lf 130854635290686) (lf 1712331) (lf 1712331)) (lf 3211553) (lf 819738701776470040)) (node (node (lf 12148056197) (lf 81372987424776) (lf 12148056197) (lf 12148056197)) (lf 135804250415303) (lf 3490135) (lf 123158725361736)))) (node (node (node (node (lf 1204357) (lf 864790088797028396) (lf 1204357) (lf 1204357)) (node (lf 95668988559498) (lf 7453232278088559411208) (lf 95668988559498) (lf 95668988559498)) (lf 136904298930391) (lf 3285391)) (node (node (lf 385055) (lf 819754095744565300) (lf 385055) (lf 385055)) (node (lf 1499317) (lf 7969714097152671875092) (lf 1499317) (lf 1499317)) (lf 1108012517094375590) (lf 136349911810055)) (node (node (lf 30238247673875) (lf 1117015865104990262) (lf 30238247673875) (lf 30238247673875)) (node (lf 47834058006599) (lf 107762877497376) (lf 47834058006599) (lf 47834058006599)) (lf 210014640652382) (lf 7517011979)) (node (node (lf 12819112095) (lf 1035945568885309526) (lf 12819112095) (lf 12819112095)) (lf 14966972615) (lf 3244337) (lf 963853890255241240))) (node (node (node (lf 4630585349) (lf 100062672109612) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 7453367386077380771848) (lf 3154468903) (lf 3154468903)) (lf 1826911) (lf 3539321)) (node (node (lf 1695919) (lf 9150485879449511854132) (lf 1695919) (lf 1695919)) (node (lf 172627486720042) (lf 114359142055956) (lf 172627486720042) (lf 172627486720042)) (lf 7449927759) (lf 900818886352863243)) (node (node (lf 1253401) (lf 900825486107148352) (lf 1253401) (lf 1253401)) (node (lf 44535120453701) (lf 7305793448880598712356) (lf 44535120453701) (lf 44535120453701)) (lf 3211529) (lf 1116978479696379928)) (node (node (lf 7084274890716363292816) (lf 136354475212900) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1728595) (lf 3473723) (lf 105563585773612))) (node (node (node (lf 73735) (lf 109958679560236) (lf 73735) (lf 73735)) (node (lf 35737416605713) (lf 6493929530858903093260) (lf 35737416605713) (lf 35737416605713)) (lf 1013431976446263456) (lf 85772108652568)) (node (node (lf 11879587985) (lf 1035926877858742324) (lf 11879587985) (lf 11879587985)) (node (lf 864796144030826654) (lf 6494019608349008805910) (lf 864796144030826654) (lf 864796144030826654)) (lf 1666396739890462770) (lf 100062269456391)) (node (node (lf 14563877015) (lf 1117015865776078912) (lf 14563877015) (lf 14563877015)) (node (lf 972891882211819716) (lf 8781505956480817807402) (lf 972891882211819716) (lf 972891882211819716)) (lf 3227927) (lf 981883685014241304)) (node (node (lf 12013887651) (lf 6124949611188743929864) (lf 12013887651) (lf 12013887651)) (lf 565269) (lf 3342667) (lf 123157517402166))) (node (node (node (lf 106507) (lf 7114358828) (lf 106507) (lf 106507)) (node (lf 1482805) (lf 7969786150348663422988) (lf 1482805) (lf 1482805)) (lf 195719848296484) (lf 1116976278524854279)) (node (node (lf 7748434236364146507923) (lf 1008916279908171830) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161584323) (lf 122055857782806) (lf 14161584323) (lf 14161584323)) (lf 7986798647) (lf 109960223293512)) (node (node (lf 88521223348365) (lf 119860190117960) (lf 88521223348365) (lf 88521223348365)) (node (lf 14027366541) (lf 114362363281476) (lf 14027366541) (lf 14027366541)) (lf 3195173) (lf 7379562404179991855128)) (node (node (lf 56628540137507) (lf 6493929528659879837704) (lf 56628540137507) (lf 56628540137507)) (lf 9076798002144061571222) (lf 3277151) (lf 119861130002518))))) (node (node (node (node (node (lf 155653) (lf 14631010410) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 7453205256490795139080) (lf 15503581351) (lf 15503581351)) (lf 5973401673) (lf 3391845)) (node (node (lf 1269899) (lf 7517061164) (lf 1269899) (lf 1269899)) (node (lf 12148170917) (lf 108861046964236) (lf 12148170917) (lf 12148170917)) (lf 65427854647335) (lf 98966516621364)) (node (node (lf 3556974613) (lf 963870382527004726) (lf 3556974613) (lf 3556974613)) (node (lf 8338874188302428700867) (lf 90170691190816) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16577781975) (lf 117656804687958)) (node (node (lf 87971467526284) (lf 1117015866312949832) (lf 87971467526284) (lf 87971467526284)) (node (lf 5436465223) (lf 118760544075846) (lf 5436465223) (lf 5436465223)) (lf 3309863) (lf 864774698452910104))) (node (node (node (lf 1597575) (lf 98962757812268) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 6494019600652427411464) (lf 26941055131661) (lf 26941055131661)) (lf 123709622395033) (lf 3359091)) (node (node (lf 1302673) (lf 1008911881727377460) (lf 1302673) (lf 1302673)) (node (lf 2039991) (lf 8191102047635353419796) (lf 2039991) (lf 2039991)) (lf 1630363545428901930) (lf 100064886702124)) (node (node (lf 47832447049751) (lf 1035927976967716918) (lf 47832447049751) (lf 47832447049751)) (node (lf 98531217785703672605851654) (lf 114359947362336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3187075) (lf 136348502524010)) (node (node (lf 1318945) (lf 1117010363385987158) (lf 1318945) (lf 1318945)) (lf 62127843385361) (lf 3473717) (lf 1117015863091724312))) (node (node (node (lf 4630683653) (lf 119859652853804) (lf 4630683653) (lf 4630683653)) (node (lf 11879702699) (lf 7969885227341442498568) (lf 11879702699) (lf 11879702699)) (lf 123710025195727) (lf 3383707)) (node (node (lf 2214731785) (lf 119858847842356) (lf 2214731785) (lf 2214731785)) (node (lf 1564735) (lf 7305631311597431685142) (lf 1564735) (lf 1564735)) (lf 131407076245678) (lf 98963160465415)) (node (node (lf 48930482233367) (lf 8486466149786613104704) (lf 48930482233367) (lf 48930482233367)) (node (lf 48933166964745) (lf 7674728331454972461094) (lf 48933166964745) (lf 48933166964745)) (lf 3195149) (lf 963853888912719896)) (node (node (lf 2617548835) (lf 1117019159478976612) (lf 2617548835) (lf 2617548835)) (lf 14698602707) (lf 3440961) (lf 10469900332))) (node (node (node (lf 1237127) (lf 117654858416172) (lf 1237127) (lf 1237127)) (node (lf 12953460911) (lf 8191075021639542636556) (lf 12953460911) (lf 12953460911)) (lf 6913040483) (lf 900803497418096664)) (node (node (lf 1812127763) (lf 7379562420672666271798) (lf 1812127763) (lf 1812127763)) (node (lf 1441187619047604256) (lf 104463671476246) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1859763) (lf 900825487650652224)) (node (node (lf 14563942553) (lf 1035933474525855808) (lf 14563942553) (lf 14563942553)) (node (lf 972891882211803272) (lf 107763951239216) (lf 972891882211803272) (lf 972891882211803272)) (lf 3490073) (lf 810731503327019032)) (node (node (lf 55528894275619) (lf 76974940848136) (lf 55528894275619) (lf 55528894275619)) (lf 52232641372183) (lf 3391829) (lf 123158188490816)))) (node (node (node (node (lf 286731) (lf 10469851236) (lf 286731) (lf 286731)) (node (lf 1368201) (lf 6272631650169745866760) (lf 1368201) (lf 1368201)) (lf 48934106505241) (lf 3359079)) (node (node (lf 9887652990688889487364) (lf 7379517383576880857140) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1499191) (lf 6493929535256949604372) (lf 1499191) (lf 1499191)) (lf 131407143526599) (lf 117658214260822)) (node (node (lf 99516339626117) (lf 123159933534262) (lf 99516339626117) (lf 99516339626117)) (node (lf 6778560517) (lf 91270202834976) (lf 6778560517) (lf 6778560517)) (lf 206716307161176) (lf 15034171527)) (node (node (lf 2080595991) (lf 1117002666804543560) (lf 2080595991) (lf 2080595991)) (node (lf 7449731147) (lf 118761215164496) (lf 7449731147) (lf 7449731147)) (lf 3260715) (lf 1008916277894905880))) (node (node (node (lf 1335443) (lf 864791188308672556) (lf 1335443) (lf 1335443)) (node (lf 1351106279510458380) (lf 7231916385199915925512) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 1117012018962432152) (lf 3252619)) (node (node (lf 1433739) (lf 864790092018352180) (lf 1433739) (lf 1433739)) (node (lf 1482905) (lf 96766955749396) (lf 1482905) (lf 1482905)) (lf 7584211051) (lf 7113900043)) (node (node (lf 118209782161559) (lf 1116992771199942710) (lf 118209782161559) (lf 118209782161559)) (node (lf 127008023060679) (lf 7969759141945038684196) (lf 127008023060679) (lf 127008023060679)) (lf 3326211) (lf 136347495825419)) (node (node (lf 123705863954589) (lf 14630649956) (lf 123705863954589) (lf 123705863954589)) (lf 15101206735) (lf 3408183) (lf 1116976278525476888))) (node (node (node (lf 13221568645) (lf 105560632983596) (lf 13221568645) (lf 13221568645)) (node (lf 12819226795) (lf 118756383326216) (lf 12819226795) (lf 12819226795)) (lf 122610245099727) (lf 3506559)) (node (node (lf 5436219409) (lf 123157382774836) (lf 5436219409) (lf 5436219409)) (node (lf 4362592311) (lf 6493992586751244533782) (lf 4362592311) (lf 4362592311)) (lf 202317723467824) (lf 98965375549492)) (node (node (lf 48930482233353) (lf 123159933616192) (lf 48930482233353) (lf 48930482233353)) (node (lf 48933703852041) (lf 8191291208715307974694) (lf 48933703852041) (lf 48933703852041)) (lf 3244303) (lf 1035911484024389656)) (node (node (lf 3422871587) (lf 126451354255462) (lf 3422871587) (lf 3422871587)) (lf 14698569875) (lf 3162439) (lf 119858848301108))) (node (node (node (lf 40133852274697) (lf 14630600748) (lf 40133852274697) (lf 40133852274697)) (node (lf 3691421747) (lf 90169349013516) (lf 3691421747) (lf 3691421747)) (lf 6913024035) (lf 83571944226840)) (node (node (lf 10403094675) (lf 864791190724673590) (lf 10403094675) (lf 10403094675)) (node (lf 106115624206496) (lf 107762206408726) (lf 106115624206496) (lf 106115624206496)) (lf 8121147495) (lf 105560230330375)) (node (node (lf 87421711769747) (lf 1116998268758130752) (lf 87421711769747) (lf 87421711769747)) (node (lf 14698504387) (lf 111063425695806) (lf 14698504387) (lf 14698504387)) (lf 3277083) (lf 7896026202248525037592)) (node (node (lf 10773132750418740527108) (lf 7010429355525432049672) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 119311441748167) (lf 3359063) (lf 1116998271174115392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136349911810154) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768164659336) (lf 6494001586253917896712) (lf 96768164659336) (lf 96768164659336)) (lf 8120901657) (lf 3441003)) (node (node (lf 702640716170477700) (lf 819754094939258932) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11437512784544503578646) (lf 82473304375316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1108016365720846534) (lf 15033663627)) (node (node (lf 810731505810817156) (lf 119858982158390) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1630279) (lf 7305793446681575456800) (lf 1630279) (lf 1630279)) (lf 16712130777) (lf 126458870685798)) (node (node (lf 6375596055) (lf 119861129543766) (lf 6375596055) (lf 6375596055)) (lf 14966989007) (lf 3522861) (lf 9150485864056349065240))) (node (node (node (lf 872488965) (lf 123157516566572) (lf 872488965) (lf 872488965)) (node (lf 3288719403) (lf 7305766411889671651336) (lf 3288719403) (lf 3288719403)) (lf 122060489244826) (lf 3449251)) (node (node (lf 1695879) (lf 900818888232075316) (lf 1695879) (lf 1695879)) (node (lf 2039961) (lf 104463537258516) (lf 2039961) (lf 2039961)) (lf 61030076833871) (lf 136348770959404)) (node (node (lf 7896026202252887867526) (lf 1008916280579260480) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8486466154191170060422) (lf 96768029491236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 3547567) (lf 900805697582202904)) (node (node (lf 123705863938193) (lf 136354072559728) (lf 123705863938193) (lf 123705863938193)) (lf 15101206673) (lf 3359035) (lf 1116976278525575192))) (node (node (node (lf 13221666949) (lf 123158724673580) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 81373255860236) (lf 1450033) (lf 1450033)) (lf 123710025113761) (lf 15033491467)) (node (node (lf 14026940557) (lf 98963563511860) (lf 14026940557) (lf 14026940557)) (node (lf 864796144030826654) (lf 7674593214670058078230) (lf 864796144030826654) (lf 864796144030826654)) (lf 811091) (lf 900819990092513334)) (node (node (lf 84122774184073) (lf 123158188032064) (lf 84122774184073) (lf 84122774184073)) (node (lf 119311039013063) (lf 96768432144426) (lf 119311039013063) (lf 119311039013063)) (lf 3195157) (lf 7084360455804573614104)) (node (node (lf 12013838499) (lf 5460866824533992112136) (lf 12013838499) (lf 12013838499)) (lf 729157) (lf 3424585) (lf 864791194482769974))) (node (node (node (lf 13490004101) (lf 15033253932) (lf 13490004101) (lf 13490004101)) (node (lf 417811) (lf 7969759128750899150860) (lf 417811) (lf 417811)) (lf 195719848542276) (lf 83571944275992)) (node (node (lf 12013723795) (lf 9150449851752004452406) (lf 12013723795) (lf 12013723795)) (node (lf 6644359235) (lf 108861718052886) (lf 6644359235) (lf 6644359235)) (lf 974935) (lf 1116998268757737483)) (node (node (lf 981871590588432522) (lf 963880278936961096) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14027415693) (lf 8191246189211708604484) (lf 14027415693) (lf 14027415693)) (lf 3244321) (lf 819738702179123224)) (node (node (lf 98967120789636) (lf 8781316786604770230280) (lf 98967120789636) (lf 98967120789636)) (lf 119311441649815) (lf 3539287) (lf 109961632628808)))) (node (node (node (node (lf 1335429) (lf 900818886352863276) (lf 1335429) (lf 1335429)) (node (lf 95668988559498) (lf 7674593206973476683784) (lf 95668988559498) (lf 95668988559498)) (lf 123709622509721) (lf 3375473)) (node (node (lf 647215) (lf 9150404814656219037748) (lf 647215) (lf 647215)) (node (lf 1581239) (lf 87970862596116) (lf 1581239) (lf 1581239)) (lf 1108016365720617126) (lf 136349911933048)) (node (node (lf 47830433718291) (lf 1035927976699265078) (lf 47830433718291) (lf 47830433718291)) (node (lf 56630687899719) (lf 8781532972581023940640) (lf 56630687899719) (lf 56630687899719)) (lf 210014640652350) (lf 136348502524004)) (node (node (lf 14966595743) (lf 117654858530902) (lf 14966595743) (lf 14966595743)) (lf 16040714439) (lf 3309873) (lf 963853890657894424))) (node (node (node (lf 1409392645) (lf 100063074762796) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 8191237149027105013768) (lf 7449468971) (lf 7449468971)) (lf 6376054863) (lf 3187075)) (node (node (lf 7600842271574581133446) (lf 963869283015376948) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 172627486720026) (lf 118757188632596) (lf 172627486720026) (lf 172627486720026)) (lf 7449927727) (lf 963869285364187188)) (node (node (lf 18143619768341) (lf 9150485886046581620800) (lf 18143619768341) (lf 18143619768341)) (node (lf 48933166964805) (lf 7674728330355460833316) (lf 48933166964805) (lf 48933166964805)) (lf 3227913) (lf 810731499300421656)) (node (node (lf 8264866511433774596240) (lf 1117019166458445926) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 712787) (lf 3522875) (lf 117658213859372))) (node (node (node (lf 188423) (lf 1117002666804314156) (lf 188423) (lf 188423)) (node (lf 62126769446957) (lf 82472767504396) (lf 62126769446957) (lf 62126769446957)) (lf 123709958062240) (lf 83565836697611)) (node (node (lf 14027071633) (lf 9150620987438333214772) (lf 14027071633) (lf 14027071633)) (node (lf 105015575691422) (lf 7969759134248457289750) (lf 105015575691422) (lf 105015575691422)) (lf 2023651) (lf 100062269456395)) (node (node (lf 10268876937) (lf 1035933474257403968) (lf 10268876937) (lf 10268876937)) (node (lf 7969930299079227113608) (lf 114360618450986) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3293463) (lf 1008905282778464280)) (node (node (lf 15235113123) (lf 6272523563778688778248) (lf 15235113123) (lf 15235113123)) (lf 1531272257321074708) (lf 3178833) (lf 100066027929654))) (node (node (node (lf 221195) (lf 7517012012) (lf 221195) (lf 221195)) (node (lf 169328347856932) (lf 96766418878476) (lf 169328347856932) (lf 169328347856932)) (lf 1892455) (lf 1116976279532273688)) (node (node (lf 1220629) (lf 900819987743703094) (lf 1220629) (lf 1220629)) (node (lf 15235326147) (lf 130851950936086) (lf 15235326147) (lf 15235326147)) (lf 7986667575) (lf 1035937874518523976)) (node (node (lf 720662262378037388) (lf 1117012567778066504) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1712269) (lf 118760409858116) (lf 1712269) (lf 1712269)) (lf 3227941) (lf 7896071238244798824472)) (node (node (lf 56628540203047) (lf 7305586267904576503816) (lf 56628540203047) (lf 56628540203047)) (lf 9076770979996205891734) (lf 3318163) (lf 117658213974102))))) (node (node (node (node (node (lf 286725) (lf 14631010416) (lf 286725) (lf 286725)) (node (lf 15503646887) (lf 7969714090555602108424) (lf 15503646887) (lf 15503646887)) (lf 8120901719) (lf 3424613)) (node (node (lf 1400971) (lf 136347495776300) (lf 1400971) (lf 1400971)) (node (lf 12148170901) (lf 122055186694156) (lf 12148170901) (lf 12148170901)) (lf 13208400242012121219142) (lf 100066028216374)) (node (node (lf 10182836929063844724740) (lf 8486466144289054965814) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1613893) (lf 7305658338692754096160) (lf 1613893) (lf 1613893)) (lf 16577781943) (lf 1035945568885194759)) (node (node (lf 2214846491) (lf 1035937872303915080) (lf 2214846491) (lf 2214846491)) (node (lf 6376005711) (lf 122059079008326) (lf 6376005711) (lf 6376005711)) (lf 3326247) (lf 864774698855563288))) (node (node (node (lf 1204363) (lf 98963160465452) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 7453250292487068925960) (lf 24741897609229) (lf 24741897609229)) (lf 136904298930329) (lf 3391859)) (node (node (lf 1433745) (lf 864790091213045812) (lf 1433745) (lf 1433745)) (node (lf 16711606425) (lf 6494019607249497178132) (lf 16711606425) (lf 16711606425)) (lf 1630361895557480490) (lf 109960223064108)) (node (node (lf 84022336846697872777953286) (lf 1035927977370370102) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 98531217821735768159698950) (lf 118757993938976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3195139) (lf 136347495776267)) (node (node (lf 35736342749209) (lf 1117010363386036310) (lf 35736342749209) (lf 35736342749209)) (lf 1513254010252492816) (lf 3506485) (lf 1035911484024848408))) (node (node (node (lf 4630814725) (lf 123158187737132) (lf 4630814725) (lf 4630814725)) (node (lf 12819243183) (lf 108860778528776) (lf 12819243183) (lf 12819243183)) (lf 123710025195679) (lf 3408255)) (node (node (lf 3288473609) (lf 119858847891508) (lf 3288473609) (lf 3288473609)) (node (lf 4362592311) (lf 7969714098252183502870) (lf 4362592311) (lf 4362592311)) (lf 62129856716849) (lf 98963160465419)) (node (node (lf 48929945346057) (lf 963875880487796800) (lf 48929945346057) (lf 48929945346057)) (node (lf 48933703852101) (lf 7674737338654227218470) (lf 48933703852101) (lf 48933703852101)) (lf 3244301) (lf 119856968335384)) (node (node (lf 2885984291) (lf 7517061220) (lf 2885984291) (lf 2885984291)) (lf 14430134467) (lf 3473729) (lf 136349911810092))) (node (node (node (lf 1368199) (lf 1117010363385823276) (lf 1368199) (lf 1368199)) (node (lf 12953460881) (lf 87970325725196) (lf 12953460881) (lf 12953460881)) (lf 7181475939) (lf 963853892201398296)) (node (node (lf 3422740499) (lf 7896071254737473241142) (lf 3422740499) (lf 3422740499)) (node (lf 175926222913568) (lf 7305793441184017317910) (lf 175926222913568) (lf 175926222913568)) (lf 1728691) (lf 963875882433953856)) (node (node (lf 7969714099905612644488) (lf 9150620994035402981440) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1663051) (lf 108863462883376) (lf 1663051) (lf 1663051)) (lf 3522841) (lf 9150395792063801491480)) (node (node (lf 55528894341157) (lf 5534689829625983565832) (lf 55528894341157) (lf 55528894341157)) (lf 103367511432038939215151174) (lf 3473749) (lf 105563586068544)))) (node (node (node (node (lf 548875) (lf 10469900388) (lf 548875) (lf 548875)) (node (lf 1450149) (lf 6493992579054663139336) (lf 1450149) (lf 1450149)) (lf 66526426882073) (lf 3457383)) (node (node (lf 1206973497100812292) (lf 7896026217641687826484) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 30239992635415) (lf 7010438369321756573716) (lf 30239992635415) (lf 30239992635415)) (lf 127008828350631) (lf 117658214293590)) (node (node (lf 6641530511650192507012) (lf 119858982060086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 13490495683) (lf 93469226123296) (lf 13490495683) (lf 13490495683)) (lf 25233924214) (lf 14630649863)) (node (node (lf 4228112411) (lf 109958679838792) (lf 4228112411) (lf 4228112411)) (node (lf 6375989319) (lf 122060286967896) (lf 6375989319) (lf 6375989319)) (lf 3375405) (lf 900803495069286424))) (node (node (node (lf 1597587) (lf 900819985864507436) (lf 1597587) (lf 1597587)) (node (lf 1351104630041640972) (lf 7453277314084833198088) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1117015867454455960) (lf 3375481)) (node (node (lf 1695883) (lf 9150449850652492824628) (lf 1695883) (lf 1695883)) (node (lf 2039989) (lf 7231979442191768993812) (lf 2039989) (lf 2039989)) (lf 7584211047) (lf 136347495268359)) (node (node (lf 118209782145171) (lf 1116992771199991862) (lf 118209782145171) (lf 118209782145171)) (node (lf 127008023044291) (lf 93469494558756) (lf 127008023044291) (lf 127008023044291)) (lf 3449251) (lf 136348770959472)) (node (node (lf 123708011454623) (lf 136354072559716) (lf 123708011454623) (lf 123708011454623)) (lf 123709085573321) (lf 3424567) (lf 1035911484293300248))) (node (node (node (lf 10000375941) (lf 1116998268757737516) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 8781623031379431981064) (lf 16040452267) (lf 16040452267)) (lf 122610245099679) (lf 3539327)) (node (node (lf 9731940489) (lf 123157382823988) (lf 9731940489) (lf 9731940489)) (node (lf 516151) (lf 7305649325995941199894) (lf 516151) (lf 516151)) (lf 974947) (lf 1116991672695062580)) (node (node (lf 10330573015638421454868) (lf 119859653148736) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12101460469257547055112) (lf 118758396592166) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 3260687) (lf 83569997611032)) (node (node (lf 6644097059) (lf 1117019159479009382) (lf 6644097059) (lf 6644097059)) (lf 729171) (lf 3227975) (lf 98966516301876))) (node (node (node (lf 9739988966106397196292) (lf 14630649900) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 434227) (lf 7305658327697637818380) (lf 434227) (lf 434227)) (lf 15504007363) (lf 83569594793995)) (node (node (lf 12013707411) (lf 8486367065097252634678) (lf 12013707411) (lf 12013707411)) (node (lf 4765294659) (lf 8781532967083465801750) (lf 4765294659) (lf 4765294659)) (lf 8121147479) (lf 105560230330379)) (node (node (lf 120407194837147) (lf 963880278131654728) (lf 120407194837147) (lf 120407194837147)) (node (lf 981897982089117834) (lf 114361960628286) (lf 981897982089117834) (lf 981897982089117834)) (lf 3293467) (lf 981884784525885464)) (node (node (lf 10773348923200854310916) (lf 7969660047360073564168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 119311441748119) (lf 3408215) (lf 963880281889751112)))) (node (node (node (node (lf 1106053) (lf 136349911810160) (lf 1106053) (lf 1106053)) (node (lf 7181017131) (lf 7231871349203642138632) (lf 7181017131) (lf 7181017131)) (lf 66526426767385) (lf 3457387)) (node (node (lf 139271) (lf 8486322028001467220020) (lf 139271) (lf 139271)) (node (lf 11437512780695877238806) (lf 6125039689778361270292) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1108016365720846502) (lf 126454307283046)) (node (node (lf 810733705035423876) (lf 123157516943414) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 47833655337027) (lf 7674728328156437577760) (lf 47833655337027) (lf 47833655337027)) (lf 16712122584) (lf 15033491568)) (node (node (lf 10805829787) (lf 123159664427094) (lf 10805829787) (lf 10805829787)) (lf 13893198023) (lf 3178801) (lf 1008923974476415000))) (node (node (node (lf 1409359877) (lf 100062269456428) (lf 1409359877) (lf 1409359877)) (node (lf 3288719399) (lf 7969849198544423469064) (lf 3288719399) (lf 3288719399)) (lf 122060489179290) (lf 3473785)) (node (node (lf 1433759) (lf 900818888634728500) (lf 1433759) (lf 1433759)) (node (lf 1116998272919437464) (lf 107762072190996) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 7449960527) (lf 864790088797028363)) (node (node (lf 7896026205551489900678) (lf 900825485301841984) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8486466157489772093574) (lf 7969849213937586257956) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 3383707) (lf 119857237655576)) (node (node (lf 123708011454621) (lf 15033253988) (lf 123708011454621) (lf 123708011454621)) (lf 123709085524113) (lf 3391803) (lf 98966515908652))) (node (node (node (lf 13221798021) (lf 109957874253868) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622125) (lf 6051207673089068548108) (lf 35737416622125) (lf 35737416622125)) (lf 123709622460577) (lf 136348502523915)) (node (node (lf 10805715081) (lf 1116991671688265780) (lf 10805715081) (lf 10805715081)) (node (lf 105565935550638) (lf 7969741119849947774998) (lf 105565935550638) (lf 105565935550638)) (lf 811059) (lf 963870384875814966)) (node (node (lf 10268893333) (lf 123158188081216) (lf 10268893333) (lf 10268893333)) (node (lf 119310502125705) (lf 7969849217236121141290) (lf 119310502125705) (lf 119310502125705)) (lf 3162391) (lf 7379508360984463310872)) (node (node (lf 15235063971) (lf 5903588682303826657288) (lf 15235063971) (lf 15235063971)) (lf 729109) (lf 3457353) (lf 900819991501799478))) (node (node (node (lf 13490135177) (lf 15033303084) (lf 13490135177) (lf 13490135177)) (node (lf 12148170915) (lf 93467883945996) (lf 12148170915) (lf 12148170915)) (lf 195719848542244) (lf 83569997447179)) (node (node (lf 14161207443) (lf 7896107283534492270646) (lf 14161207443) (lf 14161207443)) (node (lf 5570650179) (lf 114359276273686) (lf 5570650179) (lf 5570650179)) (lf 974903) (lf 119860190306376)) (node (node (lf 88521223397517) (lf 9150548940839411433544) (lf 88521223397517) (lf 88521223397517)) (node (lf 1663173) (lf 108864805060676) (lf 1663173) (lf 1663173)) (lf 3277089) (lf 819738702581776408)) (node (node (lf 1368103) (lf 5903633718300100444168) (lf 1368103) (lf 1368103)) (lf 9076798002144061571270) (lf 3211615) (lf 109961632677960)))) (node (node (node (node (lf 1597573) (lf 963869282075574316) (lf 1597573) (lf 1597573)) (node (lf 11678343306) (lf 7969741112153366380552) (lf 11678343306) (lf 11678343306)) (lf 136903762043081) (lf 3408241)) (node (node (lf 81605370723245044590002182) (lf 7379562419573154644020) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953510041) (lf 6272631656766815633428) (lf 12953510041) (lf 12953510041)) (lf 61030076604459) (lf 136349911965816)) (node (node (lf 30238650343447) (lf 100062672486454) (lf 30238650343447) (lf 30238650343447)) (node (lf 56630687883331) (lf 7674737335355692335136) (lf 56630687883331) (lf 56630687883331)) (lf 210014640521278) (lf 1117019160485757030)) (node (node (lf 10671579287) (lf 117655261184086) (lf 10671579287) (lf 10671579287)) (lf 16040845519) (lf 3375413) (lf 9150548914451132366872))) (node (node (node (lf 2483134469) (lf 1116992771199516716) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 107761266884616) (lf 4228243495) (lf 4228243495)) (lf 6376054815) (lf 3219847)) (node (node (lf 1140957193) (lf 8486466143189543338036) (lf 1140957193) (lf 1140957193)) (node (lf 172627486654490) (lf 122055723565076) (lf 172627486654490) (lf 172627486654490)) (lf 16040902862) (lf 123157383012404)) (node (node (lf 13745439023113) (lf 981902379396546624) (lf 13745439023113) (lf 13745439023113)) (node (lf 40136939708425) (lf 7674737337554715590692) (lf 40136939708425) (lf 40136939708425)) (lf 3293449) (lf 819738698689380376)) (node (node (lf 8265006124671624773784) (lf 15033303146) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 680003) (lf 3350935) (lf 14631010348))) (node (node (node (lf 319495) (lf 119861129429036) (lf 319495) (lf 319495)) (node (lf 62126769446929) (lf 6051225687487578062860) (lf 62126769446929) (lf 62126769446929)) (lf 123709957996704) (lf 83572212203544)) (node (node (lf 1543675923) (lf 98963563561012) (lf 1543675923) (lf 1543675923)) (node (lf 1581121) (lf 7305703369191469744150) (lf 1581121) (lf 1581121)) (lf 2023635) (lf 100063074762759)) (node (node (lf 14563877013) (lf 105560230625344) (lf 14563877013) (lf 14563877013)) (node (lf 936859236700815496) (lf 7969849220534656024624) (lf 936859236700815496) (lf 936859236700815496)) (lf 3326231) (lf 810731502521712664)) (node (node (lf 8338730055520019054755) (lf 6493884492663606050824) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1761367) (lf 3244369) (lf 100066027978806))) (node (node (node (lf 352267) (lf 136347495727148) (lf 352267) (lf 352267)) (node (lf 169328347856916) (lf 7969849200743446724620) (lf 169328347856916) (lf 169328347856916)) (lf 61029808365607) (lf 1116976278524854283)) (node (node (lf 1677893651) (lf 900819988146356278) (lf 1677893651) (lf 1677893651)) (node (lf 13624729795) (lf 6272631660065350516762) (lf 13624729795) (lf 13624729795)) (lf 16712130791) (lf 109960223391816)) (node (node (lf 87971467575444) (lf 123158724902984) (lf 87971467575444) (lf 87971467575444)) (node (lf 1613965) (lf 122058944790596) (lf 1613965) (lf 1613965)) (lf 3162407) (lf 981890282084106264)) (node (node (lf 10846928735012479320070) (lf 7969669054559328321544) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 9076798002144061472918) (lf 3342687) (lf 15034171548))))))
set_option maxRecDepth 524288 in
private def p17871 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb025f7c08100fe2fba60fc6330c292fbe23384a6858709c416782c28ba3017c2e88bed17a22fbc0068200983b020c06880bc86a70be41a983308b9b0c942e6807298370f142194c19833e03cc0b94c1783260a440934491878a110c219448d891a12442744bff97aa08025f4c355066d0556075815502212f8629c83870b952f5e0d181308c8b0bbc191463f81d604e22b9c1ab011e15142b942fd85fa0c4a31ec26f057518d613e85a10b860b82037c53d00dd16362c0856902d515b62c6856d02d5174e09485d302d507560ea81f48c5b2ffc039462b81d604c2314cbff00dd18965eb806e8c47172417142fd85fa0bec27446218526186e2d5859e8b0b08dc01fc0c3007e08a42c240538512014c08a461783222f822c2c07b17d1024603d80908a57017c2c2452589e214aa1fcc0610a4903861fc83fa80e303840384607831218822c4c23b0b11075e1a681d680e7016c039406f80b601ba0ffc05f03fd086603f821882d701f40b5432580c20c92046c07b01190c8e0308322864f0184193412980ba04a2093c05d024d0da60408368811f01ec04746018c6a18a22f8c6350be1175631a85d48b5f18d42d745638c6a158a2fec6350c0d14a631685288afb18b42be45cb8c7a17f2291c63d0a4517262e585c88b7b172c2de45a98b9616a22cac5cb0b29159e2e585668bd318042f446118c46185a307c6230c1d175e31185d68c13188c304452d8c8a14b2306c6450c2117fe322860c8b7f16fc2ff45e18b7e17822fdc61b0bf515de30d85768a4f18fc293457b8c7e15ea26dc62b09b514b631284da802b14b400a45298a520052293c5270029148e291801481af066c06b424b810e092a10dc08704350876043821c843f021c10f4221810e0882199c069066504c60328130826f019409b413980ca04e203cc06300f102560418094826b019409a413380ca04ca0b9c08502e50cd60348334866f01a419b433180d20cc20e1c2ff0385058e02681628b27188c2c94bf3818e2fca20fc41f0a02145a60ac457037d06760ce84530379176e2df85da97cf01ec0618229007e02325eec2f906252f6619683fc9743021c5d0420180be08022a7c06317b1027e2a7809e97b3107420c80788a97109423040918a960242320c265017917362e685388b9f0c3c1af454980b6027c2a4863d0a7201cc00385848a9b027c5f381288013027c2a4854d0c7a18b429c85cf00120c8a1b7c08906dd00260048072800b0a4400245538aa6027a313c09f0a9218f429c80728c43016c0a181288bfb152404f45858c4208022aec6410c4e136a29fc05b007201ba002c05b000a17f42c281ff0022001c5ec400580b614fc2ae80048a7b14f431685718aea06aa2abc5710aad174e2ad856a8aff005404f8bdd0a4d15562df85d28a9715fc04f41078a96027a038c03700b603140388555020d304e60582e698230b241704c0f8c8e16de32085b6981b06c40bf4c0b8c661712299c5330bd11936275850e8c6718d431945518aa2027a2f9c5f30c0219322f2c6410bc9302609e827e980f09bc13f4c05978209f2601c1b705d93006137827c8c8709c416782bc8b6b19143218bc88aab155431f853a8a5709bc15e85b50c8a18bc2874161819e14aa06bc16105d2035c0dd4bfd84de2ff22c1c62d0b052ffe316853c97e7017c5f9412b80ba027c5f3812a97fb09f45da82bc97f719142da40dd81ba115c0e04bf980f608a40484bf784fa2fd65e0850e97e700dc0374bc39786143a2a2c63f0a89165e2cb826297d72e6c3014bd389b62f4c301458980fe017c0e58beb0432160431f858897e3017c5f54be5813e023c2bfc5490c7a150a295c08300920252292c57f0b0a149429585390ba22f925f7c54d013d2f965f2807297db18b42e74beb83960802002c06f000a049a5f4c08d04c2151431f85988ab718b42ad4be78ab618b42a6459d8a5616725f2c00906492f8e31e855697c301745ed456d8c3615b25eacbd50afd2f7e31e857e8ad318fc2b445cd8c7a17325eec63f0a952f6e04f85490ae314942b881aa97b3049c0378bd78aae2f5631e853897a719143124bd18a5616125e7c1b708bd2e7632386138c82184a310c585013e14ac2a84597813e165c31e85488a6314c431045b389d614dc28e4175810a05d216cc4eb17390b5e16c80b705ad14d629a85b2976b2ed42da45338a6618e25e6cbbd0a6f14dc3214bcb89da14325e4c4eb0a3d2ebe5d785b4978f09bc5e2c511178709fc5e0c6310b4319042d0452f8c6614bc2e282e08a6f14dc3178510977f13ac2884bbd89ee147a5ddc2e3052a2ee62e085ab8c8a16aa2d1c5a305c614bc2e24bb78c862ed6322859e976709b413f4bb182460a52314c62909b515962998564975f19143174bad836e11825d5c52f0b5e0a522f6c6450bd9093631a85a28437093410d4ba984be06a4173424b849608725d3c51b0992190c322861c974b13dc5d1c2cd0525075e1a08a4683ab07540eb84e887f314141fc8069072e0cca0e1c069072e0cc20b1c0d700c6058c1ac8078837f070c05281be8bbb0e9c2e6863d0bb90ffe1ff84df07f12e86127821e973f143c23b86058c620ede320860481f303c407c817e875f0ebc1db80bc973b143c28e862f173719143214b9989de103c2884b9789e214425cac25d09992e4e13882c70575) (ReplayFast.packedGroup 6 0xce458c4b79842e2e4a5bac4af090d14ce299851289bb01a403284e309ba100259fc4af059a315224ec4ef0a21064e0c9849d167e1274034837916892d8e0348063148d0d060318a4306812d165bb834b17092bae5ff819294870d14575419380d2018c5a281d716c6064c5214b63868a292a5a2c55103262bae1a18b8c957f02cc05182eb04d100960128abf15d60d0c1a28b8d167f0cfc1a2837916f92cee01c80c5028606240374b21839614aa58fc1e705062c5e0ce847a95d7009455f80690b9a00940348aeb17092c5611d8bf095d72afc1a5806906f22dda574c72b04ba1bca0c9c0690b9900160c98004957f00940348063157e291c0318341949a018c1a08a4a95cf16d432645998af6166255fc025093b018c526837900d2018c523833d80c60cf451f4025957e018c012849d08a2294224ec025093a0ce4573833b00c62c6451f4ae7804a14f60318a4a893b018c0128069148d009655f849d004a0cfc1a4806900ca14f4228845715e62c840af81430cdb0c2c336453d80d20194010801717022bc40af8453022a2c7c14480c50286062429e8b3e804b12740af849d157e2d142288453004a2bac062833900d201940108017022a0a2458c8ae906862b9c58a8b3a95d303140328ae9167a2c560c4853c804b0ce40348025002e0c4c58a8343162d2d1619c8b7f1633009400b83128a7b14f429f4aeb8672009400b831300d20194575834316ea2b9c2298c8095d72bac5bc8ae908a6050c58b4aeb88a2115c575814316312afe55f8c8509392afe634871900c610445268c690e32104455f8339004a005c189833f16f92afe6348719093a0ce42088c7b19052a0e2d08bb28b9b2e0c1a68b84893b127419c80b5014617341a18345157a2aec55f81cf88a20ee20e6c1cf039a14b2316c50d0b0b14b4317455180c62932242c4e309ba0ff2073c23700b2041c2a8862d0a4e2f44242848101ce03a40ff852d18d618bc286867c837b057c05880a300ce2c5c5a28c79037a0bac0bd8b6305be16145414c85867231a463d449d80d22ae224cc49d09ba126263cc0b1014631e2641c069170932060a18b1498ff13ac28d442987be10a263ec1c50c5931ee0af842e98f305940e04c7785922f2263ac0b1004205d2639c5a104f931c623284748cbf197c28945cd80c627ca003c013000e1732637c06500c62802636c063141531ae08f811b0afd18d61368634949f1a4c3014a4580d2018c527848314892e9e27984af174d31a61598c2f8166028c134806700c60abc56e821497ff02d405183b897b30b345de8bbb85c22c062e4864e95bb005c01181f49553168413f4a9984aa0852545c14302922a522f5c5eb0cb118b611b852a87f30fe410045df831a063c5dd40cf874e18b42ef40498092033c03c45d3831a039409e85d28c1b18342cf4a618f9e041439c45eb820a1a022f3c631076e11d2140c30b05020f7426a84d908f2067413f42818bce17ac30485a90501297e18589eb88ce11d2351c3c508660ccc200469f895611ac2504699859a0b8a34ac46708ee1a4e617860a8d1f2ffc03940198112020c015801906260e02344cb9b0a391a1603b8421065a0d8232fc6310cb71684603402785661a7c01386a505521a8c158865f057309c42788415020a2f120cec6090b4902160418085030505660418085160100a62828bd8804f009c1548c5905d60ba40ac8083010e00a453b822916a900a61548c5905d60ba40ac8087165e006401481f482b3020c00c802902b20ae453c81f514d1056600c802914c207d452f402785620acc34f8159004e0674344454f849a30020cec65b015602840de854f0d1e103c091868501420224043808515ba067421b86928a9f02242a7402785620aa40ac8689004e1a1610b86988a9f124434940278cb6009c00c810f0142021c3428a991516050c0a2812313d62aa4347854f0d29319e16782d898cb2a041138b3894f3089c1118a78966318c42d08c0094c3020c042822704462982534ca69044a2cc2621c46708ed2c060db81808d0b196c082868495ff13f45d8469f8d3e020c0138019010a0ac41548c4294bf020c043808514be2bfc1128b0098bf18442dd41598156009c09c8c5f02b21a4a630c4f118c1318e2db85ac97572eac3244c61852a144429a863a98bf02240428c5d878a10e20acc027015605640984c5b876211820acc083010a05640ab817c98b3020c042818083bb180432441db83b60774274452380be071429149d78186032c4eb4c57838a07b262ac4f30a39314e1ce83368b6b16d43174b4f97222d3c2418b8498a311ec627c6050a1d31160328c44989b119c23c4c4b983e128a624c4cb188f14c431b4c41836a2e5a2edc501188100562ed8014988b01a41ff4c43822a060a620c41b0a2d30fe05f8035011d30f6293853a8a9b01742a64c3b8152029c2614c39833e03cc09c439787360cda199c397066530de12685c496b7085c2568b5a979b0b3c5e64247848e0b72301c46508ed17fe2ff8602986b109c22e4c33878a10d208bc0ed02e5044e08b801b022530c6256851c86670bfc19942818502135c23c4c2f8b5209f2616c1a508b90afe16482be985709b41668294985306cc22d4c278b7209346034c25887610d2252c4ad094906d660582e2835b06d40d680bc984709741164c2184de)) (q (ReplayFast.packedGroup 6 0x940028339011e0d0c5ff8af680230094008803d011e114422b806500de02640c58afa81330194564406f88ae01945648149018a00dc037408f80ca018c0128a00807b00946378005004a01941a18af6804b0014012833f06862e045bd8127067216fc19c80b501460ee40088025027e001419f8b81024e114458d80c5062d00965c081270022001401e813d0672018c01283a1011d00f601e812706720264634842e81332e0401e8127000a018c04c867d0836009433384510395026601e81270672142c216803d1702004406f800501320cec1c283df00c619a42218a3d032a0cf204cc127080600f428986370bae19b41a8408f80c6292c2df8a0a808314dc28d403d86722c6404d812702ca04ec00880df000a019c0318059039e01040fc831918da06241748375007a285c51689e1046e032c0958545020d00f619c83750312037c031805905de0114634803d013a02640838545011e279201ec3750312019c031803d13b6277c11b80cb043500f6033806300b200f451142e9827605940fc8c6d01be114419382ef008a0624031837505d202641c7857313c50ba6033806300b20ba450a803d13bd0ba60c480df00ce018c065857313b60ba44f143278312019c0318a17145a28f411b80cb07ca0e3c2a64319800a049c04d804103f2073c0b2813b0022037c059806700c601640118319140a286c51d8a2f03120bbc02280cb046e041c0c9821d144d0c6e0c480cb0a990c660028127013601040e7801106720df45ff81f902ca04ec0318451063206240ca8a08863302cc0318023043a282c033806314460bcc1c5806300b200f42a989e307ca0c9a174c19507ca032c11b854c83f307e4040806306ea29220fcc07b00c62792083c55903f2041a020c09b0081086e06f84290a9907e618d8128839f02cc05182b104d1072e1f28a508137049c0b28005067e07e4174809b06f62c6a04dc2e9024e05940338b0d05d200140088037024e037c0e581650276016453380bf0136083c58241cb85d207e40938165000a00440e580bf018e298a0e5c33902ca04ec06f80b501462c445f9853917c6072c10d81cf14c9086e5f9853b0a8a00dc04680df17e614e45f18c1700460894589821b161d0ba60fc8005067e004409d812705d2031401b86250672037c3038c6908510ba60c480c5006e04ec06f8451063215cc17481cb150d0c5e0c480df0aae0c5a18cc0c506f6189418bc1cb16fd0ba6062862483f3001400881f9024d026e03d81c5013614fc18b8c3c8137071403d80bf0a7e14e45f18bdf0a4604a418c809b040107e60b283430aea2c92093c00506820014008812703f20d142ba8b2683f300440fc8455000a049c09f80df05d206541c783e5067b157c0e542e9800a0d145c741f986722baa093c005068200442a88141000a0f8409381f905d211540d98c450d190ba663484110e3107e603480650cce0ffc22a866a824f05041f080fd00d2019403181670cce0ffc3358443067a0dec63a80fd02fa1962060c2a30db100f601e807b01be062404780c10a8e150c2ad85290b9607e409341cb832a0f940944005839601a455f8b67000a00445b182e900d218a2174c53d027e01a40338a8516962fcc29d8545187d001619c801116c6072c2df8004807f08a40e28237007e2fe416f85470afa160c62b81ff04f60a3415b400582ca2afc29e813f0ca200141748c7908a604fc034806700b22d2c5c18b67170e08dc0648bf3032a2f82002c53d00d2019c5a58b8316ce2dac11b80c900090b9e12e82e68e0b2ddc1a48b828c5317341bd8b448397072c0348b228aeb0624062803715b9072e0e581890a7b01940348af483972d8c0088149018a00dc0e586290ae9072e5b18011029203140d5419380fe072c293412b807a023e060808e80230044095833917fd04ae5c0812b008301a40318a47004b28fc19d8a4a802304ac5c0819300d2018c0088a4700c628fc031802508ae282a012c33b0a790046095806900c6291c012843b034a04ac22f806300820df400889d48aab01a4033850509350106095802500ca018c02083e51401010619c819302be2e040958025008210b40108017022210ec0d2845f01620df41b98181092205d22a9c1a500c601642aa855313ae03044ef4555846e2e12193c38f016a02cc0318555064e11f424184c514a5039e19d8a3e8123311c264404180c6106c51f830b0e090046095819300c6008400b8011084e0abc08a89f280232e040958063147e030403d8025032604ac59e818b18de0f941c7840300c6016417780410122083c51989f3046e057c2a980e70aaa0042048c04101820e3c0c580b300c601640118a13043a28a411d822701212e1611d8a24967b04ac1e0c06700c6288a095c3c100760d240958193004a0ce4034806515ea2e0c0ca85bf1646031456ec14300dd16fe22b8bfe87832e04095806916ed06f631b851282570d0c19f8b8116f60cfc5c0812b03260cfc5c081bd08ae0f040a18b1a837b0f041a1833f1702064c19c8065156e06f40a18aec837b2ffc0de8b3d05122b721e0c19317020cfc1e0815f156d0f065c0833f068602d40518339004a064c1c7812b07ca0f041dc8b7a8783199c0ca8403083619f428986310bca0f741e081290abf11042df855e825701945764011864e00440fd812a9703) (ReplayFast.packedGroup 6 0x144256bc06500ce31a438c83df0cd6103c2158ad693c730f4039450784e22e8a14cc06900ce019428389e309ca0a62635c06900ce12622efc06900ce12642548040807f02fc01f4187830e177a30bc07d0c2d30860258078836b06d428742e584ba0b92531ca6318cd2d4e05b80b909852d461648734825f04bc2424b33836e0612596c43b08b9278e283849a9237278c48d4175832e05d2595c05502292b1e10b82be8457085c1154a9b880e10444984a93888630ca306c60d094529ee11182e094eb088c31e45378a0a14da125c24b16a129ce1258b5114e608a45954a6b94d62d4c53d8227166529ae5358223045229d2535ca6b044a2cb2503c4990f3e070a4ffc171184127be122821e83a70b1416c419f83a60882079c19f01e604c2094c9ff153627bc0a18a9281bf037c09449ff940e27fc0a48ac6940f04f409f8a0698a3314441545a38b4609f20b6c16d02fe066407d4c2b89ee30aa633c2c905c5186e314861b1855316e0b78434987f085c61f4c0f8592303a62cc2f918952cde5af8b3704462d5a628c21711c1313e0848032989709dc13c8032981f0b3c47a4bff981e2ffa624c5af0c9103be07780f109d12d9e2758b66987f3004164855e986b0b241dc4c21879a10d260bc2cf1115154e2a98c7e98270b342d94c0f880e10543be4c05880e10543cd4405880a104c2048976934f1ed420489a697ff252c204878897f313ac5f9c3d50c451e4620884150f212fc620384150e891e7e2828496880b1e54202879e97c3219c2048752962f2c5c13e4bd7824620fa1fbc3fd17ae0fda5e8c0a7014a0b6a5e6c37f03052f0617c83349777119c2504609883218225cfc2cd05c12e762568c49177d2e3e183803c970f106462d44a5895612925c2c88903ce238a2a1c3b70a850d6e183835a970313dc5bfc2cd16fd01de1d88077084a0d925bfc4ad16eb097439a4b6789ea13dc4854b63859a181c1b74b4b89fe2d121d6c3ad08c12d162118516967b108c62d454b8762152a592c3b106c50ed61da83ad0179285e28284e9013711bc04d447188e2285a58dc4f5024608b42f9c5f307d112fe27584be837b06f423b46938d26313258cc1f103e600ca588c26d09ee1802304c32d06b506f630481bc961f07cc14545e78bce29e2316c4f10c591816286860518851e5e20a84070f2d1a26344861c8cdb0b34256866c8bf7027c2fd8440850304141404b0584ba2eea57dc09303092bae1368ae9820a09fa529c1e714a52b760b4817e8bb314a41c685d906d12afe53c8b9d0a412a1e1168bb70c512a1627a84f7111d10862108a7988ce128a534c26d14cf079c34a4a6584ba2e542e382e094c730dc13f43b3803a00b408a43ab87560eca529c26d149d29460bf8181009e04522e3c5310b8d292607b8134948712b43824a3d80a2060a51dc4ad06dd28ce2798970945f09742654a2d895e132a513c4ad09ee146a511c4ad04ba1c1250dc32d06c5285e101849a942b141c196849a809b013410a4a0994121e923c6c411082a1e32509cc4b0a1d28262098984940b12b416c45338a660f724f2c26d09e20a4a4f1c41111f51996002866493c311ac25584a293b713c4277888e93af126c24a8205098502ae05080ab038231624eac4f109de239a4cbcae90d6103460bf818301a2070239acbbb0a391c16624864c8dcb12bc26446c383ce1b0627586c08123143c25780908c6b09740f386348d8319345cf863109ae31ca069c1310801025602780d301291aee302850c8d4314bc287468b859a18d2311cc4f13d50d561aa86228c5b09b4316428188260a02341c26d09f614b20cec19d050519b65dd836e8cd302dc0dd45fd83ce17f45cb465189da143a319c1e70c5309b413e4625880e265a311c46b096612821ccc3990179186628284948c2b12cc62a46078c46193a2fec26d1809179e30a85fd13d5173600287008b7f001437245b5859a31022cac02f003e04521d9c3b3017916160d282e28b070f1c0194575982614421b7c4f7059a1472181c30306dd15ce28283f6802311ac27680108abf2ed431e4559980e2f0432645578a7e154e1fc86488aa310444c1454d895e16ca2a3c2cd1131150e30f84c88a7f13cc257851a8a7b25a425789648a6f0f2427444c198422ed460044bf8b6a1442252c31d090d11561d8842308b110a625685b288431844325851c87f318cc32643b9895e31521bdc0050d710d5660f8bca868b0c2c628434189d62e7a19ec0050d15059e03b8166864f0d5424c4319895a319a18bc2cf0c86303c28e40cf8192033a177c4f717990ba62798b74849729e453441cb89de072a095c3a10255064e02f8192845f06cc61a4071829201c2116c2cd1779086e03e807f184107e60f3822e8103020435d86c30d8e2fbc30a85fd14bd020636080810d961a8412e86b705661b4412a8683076206dc601845f058a10ec57340818d96020403f86c7094a18642ca807b00fe08b435041d988420ffa0ebc01b005e0c4a0e7c4e50935001e063800707f1072e20383bd07d5055639a84110e7504ae1a18704824f049c52581d71499049e52185cc820f012c0aa409d8342045a04dc471006501062758040811f0764125406f897e02ec260403d89da11942f3850e804b101c38140118b0a143a002c065000a00940088c6f068a2be2008c01100ca))) (q (q (ReplayFast.packedGroup 6 0x22ac14e8898818f12bc16c40918fa20e8c45588d30242237c0488403073223845df86370a62133412a85d70c6216dc2758bcf036e0ec417688b7053a0b141a2830b11320d4413880c705750e8e46f839911c20484048840309d6144431b8531172a209a1ccc121056622ac16488df14ca209a048c091115631fc3e840918122238461682e589d61ba42874091812207a627f85168123048446c809103d22382048c8df09e602420f4c8df095e13cc34482a50a8d04861d081e90fa206cc22f411d824204742bf41e9874211643b183a10806117c0d281e91182106c47084eb0a1a18ec2e487d1036e319c45541e98fa20ef427a83a108be069420188df0d8a1b1c0db88ab18b6238421188b707460e9441388d306160b2417283990b86170425883b70bca2e6c23d847507ba147c0f481e308d203fc21f857e98b71ba45cc45f587d6054c2b385f495971ba45df4a4f83ce293a52dca5b13a212cc4e94a5b895a12bc4e7444f889e316a325c4650a7e192c1744543895a150c4f546898d1213223c5c411082a101c3c54a5980aa0c4a1fecacb14b62962075c3fd01d60fda14bc123052d06760ce860298bb2ee4149415f89da057c2644c5983ce0edc2d08c8108ed2cc65988bbe976f0fc42ad4b1784de2c5a590c06918b12b6e02a859506252b2e0458a5b159608a456d402d803a00b40884669814e19a253ec10d0212026a53bc05505f9160e2568a7881e303c42c14a6d8946317c15d409d813a31724ccc44718b51e963148bb706dd1256237832f09290e6612e82e50b8e132a128c4150f490226044806704a20e62113c22714fa29b41118a768f4b10244cc47978f2e1e9211dc23b1641325e25584c8992b0b3c5de4a13942618c2649c2cf179115b662386430ada0862643c2cf15cd103e16782710246103c6304c258c860b3c0b48c25097d2d5610b8c46966b09b4554863117312cbe1678c86844f2cbc5aa822716692cbe1148225165d1a3e17c83308a931a3c2a4401f803e01e2648c0c900e5323e1118262964301fc590468f800600343474a09984e177a3c6c78d1411323616482cf11d90fce1f983ed09d1322e16482cf10592b36275851c9513051c0a5814d1511296e56682270446296a566ca57044a2b323a4c74910f1322639881050f6d321e16487689843224c41a81e7122d036606c8c2096370ef458d4baf877a2a862328a6384e21572519c4f51465039e1a180e6806300740188312944b079c61f4a0f972e2ebc5c94a0d844e089455049df89c2139424a49dd84de298a4ecc9dd141a276411189de941b08941138a0e839f13840e74027853a009a4eec9dd141a08a45124c85805e0f2c0b9c43902e610ca35dc6bb13d50dae1b584450865195632a8c6699070d9c5dd4bf589e22fd43144c8189ae09f263fc1b708b92f4e5e9847498f708dc1004c79870e033a341c4650d0531d616482d8836b13c40da4a138b6e190a1b2c07506220d922ccc76703ce1eb2160c1050fa509861378217058107b623584ab1425071e0778032813b027421940c7818e08d40e38039044609842cc81ec8be713d42f9851e98db297c20886ba988f0b3c13882ba97ef12b42514be78b0215145f34be181da03c421a4bd786da0c125d5c50508e2282c01940bf817e01ca127c24f04392c061c9833695d316bc2f8829509b20faa570c15f099928c6518814d02862b82518c9fb028a28c22e8c271057905ce0d081728ab7068c09b43258ea62f5c433401b81a206640bf4013826e04d4052801b00f1003e2e88325001e004c295452980ba017c14b43c38ab614a41e180de82af055c56bc0eb02692aa60828aa883eb015c0fa4a0b88de0cbc24d41dd83ba147a3a4c4150e9117de5f88be08ad311040b585690bed1c6625685431885192e307864a83a712b40e982ed04aa1c1230dc4f70c35001e11b80068c4f13dc5d58bbc8717016c31342f387160bcc19146558caa170a38bc1f504291c5606380728e2712a4635470d82d2177a381cbb7180d1be61168b0118cd1ba631d85c918cd1b6628582b68d7f1b9c16686d68d570b2425f46558b6e177e13782bc87cf0ef41f34041890601022a9c55d0b5a0a5a1aec30707420d7226ec33f16f5100618f83210afd07660b48642804b01a40328c690e32009438184dd0e2a1c5c2ef86bf0802142436c826d095e193400285530c621be421d85a103b22ba433545df8bbe0aa437445df98d21c6438b84dd0e2a13b4287862f17360a6c59f86d8880331a438c871709ba1c54276850f0c5e2e6c012870300d201942ef8401087614fa2efc0250bbe1c0a316c43b097d177e1e2870c89bb00943818c690e3201a4032855509ba121421d84030bbd0bd6265815f988e143a012c71318d21c64277815f0db2009435f826d17ee079c3554025804a057c36c8123055a19aa0afcc690e320a8c3358b990c62168414e829b0d7e028c05881c1004a018c6038101827e04f450540c184de14b2012c02508062b5c634871909de143431785ed18da0ef40e580c118de0014634871908061434317865500ca0164156816502be073435f8ac9152a18b4062803702020bd44f14c738072033a636cc69004a0f7c2154c3d870a033a012cc690e320f7c0128ba380ca2be256bcad718d21c6427783df05460ab436c86bf04da0a5c29a863b004a) (ReplayFast.packedGroup 6 0x2c4034806700ca018c02c84190e160ef409184c515a62b0c4fc831f01ba2b5406489e308da09cc2a944c5807a02d414c83e1185e12c433e835d020a1b3c14d86e108321c2c09183bd083e040c07f840109f6100c00280b100d201942628ac50bea146e06e845315e231e457944c5807a02d414c83e1185e12c433e835d020a1b3c14d86e103f6048c20f810301fe100432b80050162019402c831f0a4e14ec6378c911592037457b44018cae01a4033806500c601640a4813d0352069c4fe89f9004a07ec0fe841908021c2a1f0c5570e3d0d7614c803d0aae0a6401283b1083e00941ae85e3173630d4395435d853200f420c870b077a100c034806311810b6e14c803d05b60a6401e835d0aae1a721aec4b10cb21a3405a86970162028c0dd8065173218bc1f085eb06ba0a6c343812315910f8634684b10cb22e6431885e5007a142c21583bd0532100c034806306f70f7418383b106bd0d762588659083e069c0d483bd09f2194c034806700ca018c02c810301fe17ac0a4813d053627f44fc868706420c7c0e681fd0afd0a6601e8005016a1bf414c82af0e02100c20f829b0daa2e5c3178b9b167e1bfa14cc0b5000a00f463484b1056e0194217842d0a121bdc22186a2816b01a403380b5093212a414c85cd054a0abc1bd80050daa107c258866504da13dc166836f0c8e19245b185a10b5e302414a4299816a00f414c85570e490a6601e8557016a1c74012835d016a00f421185c300ce01a424c84a907c212c420f806700c6005c01182b705320b1417082550e2d0f86323841f05360dbc370435d86ba019c03480b5039e00f420184b100c60edc2f28025084619f438583bd07620d7c1838c4d07ba078407e810505161b3a1aec03d05b7106401240b5883e0b240338069093212a401e84030b6500f601e80b300d2019c24c80b50985053620384150ccd00f601e800500d2018c1ae86fc828f0b340918ae4807b00f41528603029a00f4059847d016a131425880b1014601a40338065104e146c0e085db0b7e051c56c848315f9051e05980b105b6018c0a383e10d7e28e22dfc06900ca018c523814715e9053601e80b308fa02d4262806500c60a9430185bf174605345004603816602c416d847d016a1314258841f0cf2198c25782cd16e516fe0a281430b7d00f601e84b10166028c03280630cfa180c13489971461180e38e846500c602cc05180670c0609a410a46038e3a1ac40318069000a1c041b08307083e078423c860b0b920b9c395414180ca018c54489f7028227a201ec005007a1bec034806306b900f601e86028ca30b1c53d8b928c072e3c00286ff00d2018c1b0403d8ca218c41db806700c6180c0f08a99007916fe0338063148a287a01ec6510c6e14c427684b1099600f42548665082a146a17ac4ed05e912c600285bf09620ad438045ff8b4215741e98bb2896300142df82ad06f61bec36186a685eb12ac17a435d89620d8a01ec06900c600f41ae8ae08b7f0094212806900c62c922abc42300490ba6232831d08ea17fc174455587422b8228dc06900ce2d3a258c3b10049107e01286f10b7e12c43738419083d12c625886f10aae1bcc27585110c5e2e6c28d84b10de2155c37984eb0a2218bc5cd85550dd61b4c389851c8da70b1414c82cf0da5155605a80b300ca11f425784c50aaa0f9457e455580d22e2228dc53f0aaa146a2abc5bf016a02cc5a584230dd613142578b908aab12a463586ea8963100c2df8063076212c220fc5bf00d2019462284850876155420f86f28aab15542ab86ea91830d7c18383dc916f015451e44dd89de13c436b40e781ce292c26e8b828257296c5b940e78256039c52348ab96e62db424f8b588f2f085c4db425184a21e5a44cc3cd079600ca413cb291646120c58647d18a1e18c430982f50446128a0f6c4ed03d91e2e1bf818481f70f3407d47799796307c4f041c780c6012c0e34763878a0fea374c6e90ef2101c3b646e98812105448546c7879a0442362ca0d14a9181e30383b88d2b138427284968c7f317417145ef854a1f622ebc9ed028e2a3a2e8c14513cd151e1718c0b0c99133632d85c2896301a41b185be892b0b2416787d488f7069459642c185821cea234cb430b122d6221fc2c70ba1101654e810115910e961e283a487e309bc34a43a588660f146198c1901c10e8e1f88c1918650e5e16485de86db139427084e703b6023c1278496854f0db464242318a0a125205fc035017d068e2828a0a82bb1e2c20240d982ba03620bec2c7027104ce2c98230824305a421c4091919a1f4409088e10122176c4604091826605f409088e1012210ec15282b30a2e22644558403084e2c6c3b1417d87be22dc09088e10122237c27f806f11b20e5c257831d171104ce099812111c2024421d88df1696108c46c846107422e9a099c12111c2237c0d9876302fa140c28084ff113201bc460813311b2048c2578afc82fb024422981210a2e238209cc27115fd04ce09088e10122068c09980f501ee05f2099c133054e04e20bec8c109ea230409088e101220ef408c843b11a605f42018427176e108c1f48503116e17bc274830b076e118c23a417d8fa202440d183a3187218fc09b81b308c205f41ba8439118d0e8e09082a511c10e661cf84c286a303f456e4121812210ec57382c9059e)) (q (ReplayFast.packedGroup 6 0x57e05480b90375054e1378a66802f005c0c1414d83ce2c5a033c63b0b92260c49a806711f501964c6898b126e019447e401b81e6006a0a0c98d126e06d447e4129805a0a2a090c26701fd046e3fc84070fdd04561dd83670241000e001889881e3000c078409b8006026a087c003142d040e0018a7c81ff000c32040dd80062eaa064c003189502f600183b4816b000c1d540b380062c62058c0031839028e00181ac8133000c05e408d80060eba019c003006501ce5da863280e30eec4c7806988ce298a033c2c705c2097442a4065858e13c4350806384ba215a02cc5ad15fd014e233898e80830b1c278850f0c761724170825d10a5008e30f8a2e80430b9c2e38a2e802f05d40c2400780060434627400398d2000a002c46b0949000e0018021002e12c400282a90229001601180050f16001a011c00305d6008a002c0050006001c01184b100d2018c010801705520bac08a803f86be00961be8184800f000c1548007096219940118003007e00941758b86800f008c0018017004212c4087803f00ca018c2f5805300820bac0034053804a106419e403f8d3a12c401f8003053a13740298663029a198413685eb1789014e34e8003053a00fc343868d166a1a02020c00300ca018c17581288047009400283b1000a00fc034806700c6008c1af81f5042900fe1548002800b1734001800505620a7415486650daa0ae435c403d820a2f1a01dc43b18fd003e10b85e6800f2a242e88140800712c4001800f0cc2001c33383bd019200f420180b50ce213b4288863104de15742358674801f000c25880070cce0ef400780c9007a100c20f80b50ce213b4288863b0b9218bc2d586310b6e001405980b100d2018c13d829b0cc60b5428382c714c610fc171848100e228d201cc169087d003e00184b1000e199c064803d080602d433884ed0a2218c42f2850b053201a403183bd06f610aa006c4ab145d001e2588003053200f420c866a80070a6401e8025083202d401d8709000e100c064841f001e18c42d08039000604f401f829b0dae07f41478291023613b40a181a7035218ec2e485b70962001405980b100d2018c01082d517260af44f68a3505c205ac0298483090215ac2b78a110aba2fb42ce8c8f077e00340af403f980e1af201dc003007204f401e8403016a032414c80250832003c31885e500d2018c1de837a8073032401e84031596107a01acbdf0a721c52007c511093a13b4384400d870a0c8a003c025000600f425880b100d2019c00380dd08a20f040a18b07001e2c2a003c003000e050c1e0400984b20bd2003c03d0006001c16d84b1000a019c010800d001e00d409f800916122a5c0298c73160500260338453169a2a940bd800914e100d603380631406114c510400f807a000c00382990832107c06480b5080600140ca83e50e1213b428886310c5e17942d5800f020a1af414d85070dad003e22085f917da191419183bf07b90036034806700c62d1c50c8b07027e2a8c0bd8a6f001300d4067400780d2019c031800700120e141c38a191692050c2298b06801301a40338063143a2d1c0a1838f1612114c5a64007896202c4034806701ba11440038143160e0e3c585400780d2019c0318a21071e2862001c06700ca2b640648299016a00f42018003000e009420c8709093a13bc1de862f0bda072c1c783e8800f00940018009001a02d420f80c9053200f4201800508321c2424e84ef0c5e17b40e580070ae9003620f80c9053202d401e8403000a06a40d380250a92106411f82370e1214bc24e40098006032414c80b5007a100c034806500c627f4006802508321c2424e84ef077a18bc2f683e9071e0022006c0c9053202d401e8403096202c4051806500c6054c4fb8567038218ec20c849d0e110026032806300d227f40018005083e02cc05181a9034e003c11b826913f5000e0328063140200f420f8099034e06a406484b100d2019401081490006003401c80091522014c567400988060022006c03d0192100c00280730a7615042bd85e1001a0024258806900ca008400b8a9100a60454567827b18ad003614c803d004a0324201841f09da144431b8531000a01a403283b100122bc41c48a2f075100261c78040800700f40648403083e13b4288863b0b92142c258800500ca000c004800d0076297403d803f071608fc170403b80ca2b42006c005001201cc29d85450962107c032802100a62954107807b011a2a3412b838a801312c40328021007200d452a805314ad000e01e80c90806107c27685110c76172431885e501fe0034001803b020600f4201800500b200241de83dc801b00f407f84830192100c20f800500e614e45ef81790716003460981fe82f300f40648403083e13b4288863b0b92040e11f823705c103fe16d84b1000a02cc051806900ca0084548805302f22b3c560803900fa0e2c11b826915bd0266064803d080613b428886390aca12c400280b1014601a4032814f02a600dc04c8ac50a36070204cc0c9007a100c27685110c7215940a78153006e12c400280b100ca026406e8c3d15ed0326258803d016a0a641f08c2f0cfa107c05880a300c60d74082810301fe1b3c14d86e1080203240e081010131032620f803d053202d41f08c2f096219f41ae810301fe0414367829b0dc2100427d8657000a) (ReplayFast.packedGroup 6 0x1c06480b315f6024c0e080db14d6322c573401b815613a423781030516006c07d80b2854f011c285878d0fb613c4286862f17361ffc21782a7074a10ec649413982722434278850d0c620edc15e8a5f13510af6507895484a30cbc1c240478536011a041c40308c20942023c2a9055a142c02380830dd205c46458429107505c6275850b0dd2143431d85c902e20a6606788f082e313ac28586e90a1a18c430980d100ca23b2068c25d1739020e0418c8b17e210a4432840f0e9d020e2758083180a143431d85c9035a1e142078946810713ac094850b16fe2ffa023c047065a141406883e50106244c3b788e9082a0b2421440838a0a0cb402380d108320e14238822105ae13c40b8850d16e218c46468c8b076e0ec415e86090422084c188808314d505c6196850507ca0c6420a87a281a31414196847104420b5c068890d02720b3c5ac40d181561414196847104c60e2c22689d70796139408180d1051605c4059413990d2085c4d440478552011a094c2cf0851011e1d582ad067211f41d8840109d6143c31d85c9079e011c3ea87b9019f0974608404789d6143c31d85c90c5e2e6c16b8139089e1fa4183850f0c6e14c43188613076e0b5c621846703c2011c033836707020584094822105320e0c0678a291472127c3e88c8a889f0b341b78b9f098e2dba09cc50f0c76172431785ab0c461fa409c81ad17e110061d883df065a10643048307089e10043ef845189d6188a227c4f10a1e18bc5cd844f046e188c3f4444f89e2143c31785ab0c620edc282844f08ea118c24d81f70a0d113e16b8739191a10545b8429989922e2c24f8b5c827313c409c8299141d08de6468236880332342008140875711f43ed87e509e20b1c138850f0c6218bc2db85ab172610fc1d5850686230c1c187831108ea00cc231853682730bac16387bd02721cc2220cc491861107e10280d396a60e640694401882a1dca1e5c46f06520c3c1e58bd687f312b460943f7938e270c2598c1287cb110c1c543e18e462fbc38d43cf8fba20343e087fd0fce101c17543c78fc2204c3e28b790fd50f0620387fc837306e42a543bf880e10543ce43b5880e24121d7c4df09c6275a1d5cb15052a06360c680e50b190ea619680dc86bb13b41ae438f882a1dc21b4c3690ed10e2e13183c513fe034a1c2c4e704f20fda1bdc329000d0da63c28b550e8104a613b812886bb13bc2788906867b024441482eb11590cce4e3892110fa0bac4b0432381222d54414431f90922d544af42ff88760e8461442ef8b3e16ac5d242eb842e283a0a0c8ed0ee61b7436d891f0d562b2c0a085b285cf12dc2fd42db8a16010216ac0a904d103be0778110857b106450d42ab880e2502148cbbf0c76172431885b705922cc453a8c1084c70f1422740d1800e034211fc40712dd015e61682e2809b015c026423d8b36098a11dcc01186e304207dc17101f502d605a835e846f30c44af420788762f820fec2071429076e1e3810e835303b408841a784aa0b14601417588861d8a070cc33078a038460d414183160e4425c81a90bf5038621780f307fe03841978332807b105401e411b842e1082032c2170b050106020899312060b3c27b898d028225f2020c0410fee01043eb8065023605d2032c7f10083010403281a703b609c40fe84eb07ae0f541e78bd308ce2f0c04841fd859e13ac5df84bf0c6218bc21d85b70b56190c6238169086a0eec531846508ce02442fe858913c9076e02081a704e213ac0ed83d7178622ca0d3c06500822234361882e80cb010447e88b5059e1564292806501fa04140b48c0d0f1d019e2568bba80830104033898d1326240c27b82cf0283069c2de8140834f193c618899082830b3c27b864302d22614549897713220ef4618846714c6191a033c04100ce05d4201840703fa046c2a881a712e9046e16784eb023616f432781408237190c0b4811b15261fca0fec403123623dc0d3ca93088612441d28c1905fe0ffa0bac7d70fee0b3c5df862f173613ac0a0cc310fe901c6167827109d6304c5cb85b50c6218bc31d82ef031616dc2d585c90722311c1498c11019608ea033c04100e2019c14882ab0f19019e0208071080e05d40d38141046e190c0b481fd00ce19320fec1fd021606cc0bf423787f216e20fecbf90f2105d6201891b03fa08dc47b4141880605044bf8415080e2b9c0d2878f12de10ec22d810b047e1242038c04102ea08f415e890109d62efc1678631097e16dc21d864302d201c421a42bd977e18bc5cd86310b6e0af41678643177a10a40b4843b18660aac216803b13010af647d81b703a623fa11ec98b11fa0b3c214898882eb01040d382bd120224ec5df85b3097e09c462086310c5e18ec1c8843b18c216dc2d585c90c86311c5cf8169047a032c30b8c3302e90af65df84290a9a18c4317863b0b6e16ac2e484eb127223fc6238299973e141c12e85888523100c63f82ab08860572139c647186108fe1ba8184846f06cc0858443092206141ba845a80831fc44be804103b6100c155878d18fe10ec64381fd882a1daa0edc8f9059e13c4286862f173625ec6188978807700ec573404192fa23e44bd8041126506b612e8b9e834f0b2416788e48307076c110417b842e29e20bcc367087105d60be8b9310a2085c4b94015802a0da20b5c199026d)))) (q (q (q (ReplayFast.packedGroup 6 0x21bc388870f059a2e7c2a3836f045a12e412d806881570044278850f0c5e2e6c51d84f10a1e18c42db8b7910ed01a60c582e680230014156801109e2143c31885a10f761f9c31987ca802300240348005083a13c428786310b6e0044055406984e213c4287862f0126255200ac41d0922110c1ba8c28802318bc5cd86370a6212b451382ff0991002600282ad000a00440048015080e22f200ac4f117e50026278850f0c6216840048bb30c4a03f400a80d107810056208823e8023004403480148023005400883f9066503de165812505290056066801509e2143c31887e70c460f6c54187ca80b7119c5e94015800a005402d850b01a213c454d850d0c620edc2db804114be0c7a02dc0fd021613c428786310b422ecc02d816d114d03460d9842502ce30e40bf40cd855a001200ac4f105561434318894102da2552002c005019a005420a8774802b033400a84f10f0a143c31d85c90c5e2e6c3398677059a0dbc1168391173e06d4065823903162f6a066c0cd002a1dcc5fc8004819b001400a80cd09e2143c31885b7076e0f544f58198819b005432686310b6e0da202dc8a1108629a44a1400989e2143c31885a100122eca00dc41105b5005620a800480130f643114005800a005447880090036249449585130c6e14c412b883a8013001400a87750012024200ac0050db2006c5df862f1736016c00a80d1191610a202dc82d11e6016c4774015924e0b2430a4005819a0054278850d0c7617243178b9b000a1b6400d80f7035a0b1c1dc888081ef13c4286862f0b562e6c31885b707be273413882c7087e08b46098295097603960728190819b00544b486ef0dda1e14278850d0c5e2e6c31b8531000a0f7c07b801b12ca14f41dc853f0dca1c1416882d3019a0e1c2fd40f785720242058cc09185502ae5aa884c802b02ac05880f70036005207bc4f10a1a18c42d0813915d60fe43d540b189e2143431885b7063d01a61fc833c80b7085c3bc401587f20fda008cb970c5e13c41368092800b0044002883b02e224aa008c6d900360d74002850d0c7617243188011002a16dc4d08865133a119432881bc802b001436c801b06ba143431883bd002a1ebc55087a8802314340088630802b001436c801b06ba143407b863106ba00464b28947175e257a004c1050281001636c801b06ba143431b860f00d200241ae82db18da0012006c6690161002600886d9003601a41ae850d0c6e14c40068009002900364848907001a20c200ac921106e003448e400986ba143431b85310c1e18c4309862f0672181423386bb17de0c24186809303920f6c004801501a2249a00ac277001a1b7c10b8275002a129a004c50d0c76172431b860f0e7e20f441c8ba904ee002413a805b0c76172431c8565175204740a84069802201a436c801b172e18dc29880ab049e266a055cb970c5e13c405540698db2006c0c183bd172e18c427881cb00d21e9a0e5cb970c6213c42358a628307060c008419996f21d2a0c1cb9701ef18bc2d5817c802327542868631076e03dc00888e514be23b2008c50b057a2754286863101ee0edc008893114be250a008c9d50a1a03dc31785ed0c6e183c0c187830ef60ef42358011063a122c14781ca830703dc285842d02462be409b81570026066455e8a4d02922c9a07bc50b057a03dc47383bd0672275428686370a62183c477846b04ee004447981ed09560bd464b823503a2122406681ff0b0e17841d340f7830603da15ec01b056d03de19c89d50a1a18dc298860f0c62184c07b8945129211ac255869f05ea325c243838305e603342ee40f793aa143431880f712ba05b61de806881ef11ac2868631077a298a07ac135026e055c07a80f702d90a9e3aa87810d861d0214cc65110f509de23584b50642121a131c9050d8620c212bc4af145d093e430800d133d0016490891d123e0014482411d80ba0472074c0e90785016e02d89e2846f13f45744191832215a204ec3c50139001627c800483c7247c361883a8307006c36c41418cbe024209cc89511aa0fe445340fb860a137c24d40e196d628e419f8b6881b7093c24c4071814605fa023ca77161e0bf200dc2ad0536006c23e8047055213ac1df850d0c62184c1f0863b0b9218bc5cd833300e224ac36f88f3107a24242288605012631dc0f18c1115960c341848275087a062c12d82570afd01c606d807112d1036e286862f015709c4049c4670c460f4429640478552006c275850f0c6216dc282850b01260f1c0558333008e0f141f2832d008231b4612892a815710541ea87b10c461eaa049c4eb0a1e18c42db8877137e2d5448c40479362254c48a82eb10dd006e14d82ad0036011c23e850b00820aa427580e10a1a18ec2e4809301f6038404984eb0a1a18c42f285b7076e02ac185834508ea078406d84d507ba03f414584e71849038620584170eda1d143cc879b04e20b3c10b84ad08ce29b200dc2ad0035024e5df86310c2610a42568c8d02f6322a00dc01b008e142c020847d08220aa41ef8bbf0c6218ec1db85c90126038452f80fb853220ea070cc8d0281024e5df86310b6e02ac04980db03b22a4a06dc07112a102ae5df862f173613ac038823681270edc52f401b855a0aa415380470a1610bc3c68505008202ac09c8263078a03840c1843b003609dc13c8385065e) (ReplayFast.packedGroup 6 0xa2c01482a9055e0074156802d042605841ab849916a62e843158005181e0b5c04a8125102e02b43e340a596ce046a04ac00500f31064405402d85520abc0028c0f05ae0ce410a81b5064e01e2014c2a9055e0014607808705ae00741568029050e0db401b8075041600b203ac2a90d2a073c61d8329035a032403a8214805b00b42fb8bff009609741eb8aaa805b2cdc3e3402985520abc0028c0f010e0b5c00e82ad051600a4101820b041a023c04a8ad7005a028204ac505065a03ac1b0805501e100b62fb80a517fd00a614582a9055e00741568095042605840028c0f05ae00b408382210052049405085f7014b012c12e80a481432cdc1928ae2812b0a2c15482af000a303c16b801d08fa0ce4156821504aa02dc04a89ef0c5600a405080a5800a303c40586e917fe0b8440485c107622e6c1b28bbd040e0442050cb41146e29fc5ab80bf17aa2c5204ec00502da04b44e5887f1246258c582836e80530cb401483ff090a18641cf83ae8133266404c403789c20cb41c2403596822acc5af8a3716ae00dc01a8b14810b28e45898b3916762b9203ccb7316722dbc51c838918e5012e1df89a6808f050c572401d855e0aa405782ad055e0aa423e801d0092084c108820d008e0014025828b05ae303c34a81cf073a130c1198b4316c22ce40e28a808097012402580d900f2028461d81030932281c5ee8380808f0aa415782ad003a08441068005008e303c16b828b04f21a545a98c3b037604c439d8ab515ca04f4589404785520abc15681bd003a084c1068049009601e405380a501522f4461d8499000a11f46078117043e011c0e18140808f0014607879f15260c0c095401d81ba027415682af00820de400e828b019a011a00ec1bd003a027406e82a9055e001460782d7010a0ab427384e104f2038421680e701922c840aa81a281cf014400b8377092103860e8827909c205c418988b700a203cc0ba8016819b14140f9842d0199037604e801d055a0abc154810d02122964018802b085a057400282d7181e2dc204ec01d037a0ab415782a9000a038404e83a105ae010460781db0826039c5b8409d81c20aa400282ad055e0b5c0208c0f0306049c04e80dd03660fd40c840e788ae0092070c01d0552001415682af050e043408480e707420b5c0208087181e076c070841301ba2dc41f6810e81cf0104043810301cd04b64b182cd124504ae455880480730ff409f89d8803b08040de82ad055e0aa410c801d0ff204e41b8849505ae2dc40ff842c803b086401c82a905ae0abc1568201092a0074216812b156a28e4404813f07462b92095c73303c613dc08d401d85520abc15687f9092a0b5c0668b71003a07cc028812d044204aa10cc03905520b5c15782ad04021fe424a81bd01c2037404e813916e20fd410c84570201086607082af055a03745b883f5013a06cc0c8c10b027e28e204ec19116d100e615482af055a0b5c24a80dd013a0abc10082a9055a06f414482870ff20b5c24a803901ba0384073848f042a02dc08b8a9310110806154800481cf049c07383f3085905b60b689ca83ff124440441ed925a048c4d2409d800a0dcc04e880883c71ecc25687b483b71ecc3da87ad0322150a0e2c1c517ce08020c8c30b0f59050645581908203050408089f2837b0abc15482ad05ae001460781bc825731945ac40af80de001416b812a815b09741254087800a02b405780868323064423441d182ba2dc20e5c8150fda2b1c3e341bd885e1e345b8412b981e04aa092c8f50f12213c092894a82371ecc3d6811b0ea506d661d81ac81bb05742168b70810f130c043402b80560cbc06e4087810e0b5c39486b50e5e303c5ad41b3956227b41a48aae83072dac0c18b6e81f711bc07d41ad849209a20cdc81716ce30c440a4199800a202a0c8cb5916c20894540418386762da20b8c4e104a102ee05d82d4816f02dc052826882db12b44e44167858a2b9a06ec0f101ba14140aac41f046102d618780b4819b049c066831282832a2c202410b8216280209cc41302a900ce29b81db006502ae27b80aa824f049c09c834b068e292a09cca3f069a2dea096c4130ea5049e5be8b8d06922932080c1011401049609183fc823b1eac490840f133d042e57b834915d903460cd82dc819b0be409340ab895a1a22034c1c517ce31ea01cc05514b200bc08840118a1210740968174801313ac25687d0800b001415680110012078c0484011819a00e40048011112a01a432686310b6e243c5498c8d0e1901a60088009112a23b41da8291106d004600280090072004403480778f921b0c3dc406980d22244361883280d310742218c2907620b6c1858450802300e40048005002218c41db89eb060e0c2c03b82da807300141568009122e224c61086c08023143c277826313b50026066800502760024008809117ea13c4287863b0b9218c42db829909e2143c31885b70c5e16ac1368bc317ea010c29486c303ca1ab4163843f1726141c3508295030e08d410c85890b16119407480c0802300244af803900221fa200ac2cf07710046004800509e200440d9810b030a05fc0b48951002a251c2038a130a1900e600489568023002442586c30121002600480ab09e2004428786310b6e0f7c0348039152501a6278850f0c5e2e6c51d84f10a1e18ec2e4862f1736)) (q (ReplayFast.packedGroup 6 0x22c01c8879014600b443940a3853a00e2045c2b3007101c600188d0807301c4423887710ea0b242568039159a21e201cc003104621a432386490b6e184c1cb816900720f1404584f509d6219a01cc03910e5022e001882304de0eec300846710e501c61528003104621dc423883510e621d4256807081130e6c105849880e321a41b786470c9221d42db861308ce2eec21f8115162100e64348439190621d2017c5b716a9007e017801f12ce00e4441825d13a100e600f896705920b842e185b70c7a220c10b89ce803f204401788830072167c5fd89bd1106007c4e74039938a0a743198928805f000c46e401f84de085c13082bb02d20b1400f40298a9e164200fcc03036e05fc07e81810116095444189c503ce00a41414013851a048c09d83390026007c5e08335160200bc09a810a802704ec57a816b02ae004c5918ab90292291a00ec03900e20072029c0531326000c044409d842e015e2af8c0680a7260c3fb809d13160a9448084f704e2028c04382b31276029402b8793045e10ec1de805303b9015e0918aff0c4e16bc21d85c500ad02964c582a51202028c043827109ee0274213879315fe0ef42d680530ab9028e20d897b01431244221837308b1027615282cf1201026627b829318922ef2044c98b11721b0c42d4087810e022204ac2170c1a301a043c96f010e25c4519809512ea0b2413784650772191c1db855d07a211d204ac93101270acc14e8040804731640114089800622c2043c08712ee02244b7897308ce0d02044c003116225bc0f38850810f25cc00188b108fa0acc498896f08ce25d4256808703d60a9447b826d09ee0b3451d80850842191c58a85a10c2615742c08bb317760bdc0718192810f0acc498800311621e9415288f6810b13dc220829280b32aa402c407983ce000c44e4077842e1d4a00fc337066a02a400f40758b321d4a038ca550d8a08a4553406b8b4216dc0374055800a00b6001801a805703b4595401b805a006c02781b100d600ac0388055025220d2015c50b0e920e3c534802a80d7024427586c3007a1d3a016c01b00d601c401682c5140900b600d8075056200b203ac01b00e201ac28984ad0c6e14c4265825505d901c646786c310ed00b628587490d8600ae20a875c8037013c0158403175a0ec400d402b809e06dc01585130c6218bc2d085b718b201c401682cf00dd01c662c84eb04de024c442402b809e05640db84eb012231b416d83b1179e10ec0158445088e04840b38c0280df301c1a885de80d70244361887480cf09bc04940558c9a18c42db83b70d8602442338c4300120c8c44d404f800619343178b9b09d601dc167804f0f8630c43e2404f8c9a18c42db86c301222d543e4404b9032048c40f403f80ba03a201bc00303a900d60ac836b013100ce1c880e4805b074c41d402b83a62322014c1330b4900860d28020803b1b1454f40038536000a00bc14505c5000e00182a9000a0abc52d82d7181e01bc5b94007811e036a001c2a9000a007415782ad013a001c16b8087181e000c00b809505520abc156833908fa0a24108820f0412067c0148b6703c2001421583b1005612a428e86470c92193c1db85b70b5e1724016803306be0c1c23c8c4d09ae24b457f89a480670a14194848d0166161407c402d800a25ac47a8b55109d00ae104820f04220a24156849904a60cac03880a301e60402014c02b0069005e00182a9055e001460780070422021c142820903e607c414481e1013a0074156832d075200cc24c83c908c612a45a98c3b002e10640e0878b007d000e15482af010e001c1428209042207cc0f8828903c2027400e82ad005200b40028c0f012a021c215819b0c8e16dc4048003006e10d40b481ca806f114c5db8100805b0aa4157801d013a001c0f081f103e608441048285010e00a41078289055a0014607809505ae2dc4015c5f717fe012c12e8067155500a61548005055e303c19683a9006612641e48463095201e400bc32d0ae60d8421d83070a422fac23c400785520abc002801d055a0b5c0438c0f005200dc0168203041a0814015800708560a2c13c813509ce0ec402789df06be2d4c61d8089073210cc00b8051016a0322027c32b01460212003c087000e10ac19483b10b9d00ae1568505065a00ac14584e704f2034c4ef402b855a0434084802b000d00b615482af006e100c0148005181e021c04e801d055a01d4145802d01fa04340848103042a0ea4035835906ae02545b3849909522e8428e81df009e001c1b380fa809f191c32486130ac62eec0f68150806f00a415482af000a303c04382d7003a0ab40278203041608340478055051609e401b8135012a02842fb8bff0096175c12e8067829628aa02ac00706520d841bc8362809f0aa415682af00520014607808705ae007403a828b021a04241d4802d16e217dc5ff804b04ba2d82016c28b020627bc0da81df06f61262014c2a9055e00741568029005a082c1068005181e07dc04e81990832205c0cd8b670c8e192430985af1012013c14584e704d609e40b9829306ce019c496404f800a303c0278054812b078c0524055902e066c323861310120ec41af8055102a06a436384ad02f22eea027cad7011e00146078493091e03bc40b819b009e193c09285c905c209743e3402d85520abc043801d00ea) (ReplayFast.packedGroup 6 0x13a009c0030f9a03c440487bf100e004c004802f1696200c27981030fc612bc12e80a70fb2140c5a24013802620242758003082e1f340828bc309b214cc1858800802700bc2ed87fb0222200c18e80130bdd04460f4802f08361fec0888105022a1a4415280630fb1045608187e28223000c3e64107819603ca081c29d009e0acc404404f809e2002063c28d009e1f9c146804f09e2031c001850f0c5e18ec5cd81070f9d031e16680c7051a013c40740dd8196062c07940db89ea0b3c5d84093820a018e166826d04fe16842e182e3059a16b42e18647174a2bfc03182e1045a0dbc12080cb087a01ea029c3e30205010612e8b508013014c001800900820244020888d0126010444f866d04ba2072020c0410126036c06e800911c9037604980db00a624e42568467108209b427b86330b4a167c3088b9b0a5a128451383bb06ce10ec219893281b7014c06e885908ce002406d882e81bb079c064c25d047500261528008804712bc01140679476312461540098192000c020864d0c620edc03380dd0122119c40e800900a5019e064804109d61b0c326862f00ce2162037c2e5034a0b2403740c9819209bc088893d00a60b2442e808b132104463fc802f053a264415488bb036e014c48184f7059e01ac139402785da009c090410f93ea27b428c89f0820f0dbc1168391059a09b42e485a90a6a0b841718629174a032c0c58106821b266c0888003117e218c1528907021e251408686328223266c431801f00061b0c45f410d8b3e16845cd85c30219043e159801f0036266a086c707045a0b3434c836f07220b84065818b04720422085c6510c5101ee03d8bda821301ec2fd403f80f600fa083c07b18f9040e03d831a81f701ec291409f80f6027a07cc07b0b9503de03d852a81e701ec2cb40f189d600f2077c86f0d8626b2076c3ef149102060ad80f280fb13642f9402581ca2f3c0db807d01fa009203ecbcf036e0a74603892f0b3e26d45fd81d903020dd421b407789ee0c5a03ac817095a2052022c02f00f61ecc001800f0cf61d4c3d680450006003c03e87890e761d4c3d98075050601dc2d2859f04de164c5fd822b034e0aea03fc07b008901f63da87530592000c007826f01161eca015c37f030200ac0c2407b80f618c4077407b8b6e03b4077808101e218c403d802d0b6e1b7403e807f058503c614e808181de18c42db808081df193403d40818006086c35b407b80f6163c5fd80ef01021bd4076c07d00fe0afa03dc0810d6603bc37a807b00fe308c39640818006020415a80f1020a03b2078c07b00fe197410d85bb0b2607e433740ef85661acc39380030da203bc2cf82b1053a19fc57586e281df01f45fd826081db309c10d40eb883200ba074c16b0ab61172073c733020a1f22072c00300e103865778a4102862c7206ecc4301210286136862117650036006817702bd016e02d85db0e89016e050830b077a09bc27a805b0e9d028602980a101ba1e5402086c30e850376159877b0e860974001800f0e861dec11d81e70081036e51d826d09ee17fc323400d832e0032043c2fb062501c600888e280c713f407b405998ce2ee40be4041808224dc02c88fd00c60a844c6406389d6016447e8041126e0aa445a803d053e1e3a02cc041126e0a3416d82b31319010606d802f008223f413882c900a6016427f898700c601c202cc5db010e23f428b8003084e22d402c878e81b7262402984ad18ea0a944c640c389f612bc1668b7480cb0194048404583ce119c13782171802130434985a50b3e01142c9861117f607e411584a3094e18f40618243071a063c5f240d982d2282205fc753020a20aa006c177001901e603c883e8143000c007c0bf0eca02843ac802f01b21d5c3af830b05d21d8427f800f0a2d03665a583b108aa108c3b0843b0ebe1d9429f8647076e192c638831506b5028605f802f083602843ad40bf8ece02fc3af400f817e1d9c211875706161cf404884ad001d034e0d28460817f015414e80bf0ea9033625680908193000c45d40bf98ea02442568010816b0b24427407980f2248a059c003113502be12484c2815b13e419083e680231b2436588d50022230c20383bd09de1274318862f076e184c04880ad08ce310c18683090a5a20a40e4821702f609d42ec84a680370a7402a401191aa233c02a801b082a1d9400888c88037235446780af00a6006c46d88c909220d9c1aa8090815f10442898631076e297c048401b919e2354057829d003502be20c80af065a142c36682b703fa04bc04d83b106c902be342830709d602b63118090808f28e40238b12815305f46318b78814f0b3439a403984da0bbc5d9402f815e00bc01c82c7015100e601782710072029c052c2cf011500be01780a5015a2462017c0a5005e23aa052c0a5015f000c4678039005e25644df8c3f03ce26e2052c039000600bc05680a5054a256c3618954815b0b24054c03904ba000c17085c1173602a404882171862134c05140a985c2170c2db8039047618f40f38796814f00bc4ab40a5805e2292038c4fb059a12bc39a402f853a01c40168917005e26dc25689b88117085c051402f80720b3c0388acd0c8e00bc4db407181160acc038408b81160acc4dd40a3895a0aec53685bd099e193c6184029805208aa045c03903ce0acc1f889c08073))) (q (q (ReplayFast.packedGroup 6 0x7c60182c5004e2f3c1d0829d056600cc0128005015601e438c40278876007c00182b3004e01f46018033058a00140148035013a008a014c033157e14843818130803f007c1598045011206bc0148b870896117c22e820b04260de45a9802d000a12641fa80bc80530acc01e8089035e02e400f825500060acc0228b53053a082c10980f509320014049868f005202f605380e08053008c01a81e70051024e04481af0762031c22f408984ca0acc04980bd01fe007c159809302420e7c044409382b200f203ec2b30079007e15982550006007c01380d5004e024c038807d076218745cd853f087603fe5e7803c81270014049808d095e132c32d861e81ab007c00280a7000a31c41db861f00fa2c7c516808c80fb28b403840278006009c15982b1025900ae03e8626804f03f459981b7004e0df422f402781fa06dc0bf81a100060ac407f82ed004e0acc10980d5072a0e6c224842d00560d7a07fc2c501fa0acc1588003017e06dc0bf8169000a018c0f38bfc805300cc0118029006903565998bad036e05fc0d083ad01aa056407f4145846e19220a1c0031151018e011806280130d3c00441418676002209fc33f001104e61a18008826b0d24004406d80da0022099c413001104a62068008823b0c740044013886e004a063c447002502b62218012810f0f14009407f87262fa2031c03300e2018c078807f053a046a03fc0410592134c04540758c021924618403d823a00cc256800508ce04cc01e812900fd00f6001803c80e701cc5bc403380ea02b401980c704ba000c048823b03ce00160028086804b00140124045800a011203cc00500f102fe00280be826700143e340b5800a02d200fc005003d04c60028c50825f00145c2412d800a0b02095c005181d04a6002869a824f00143574125800a25b208ec005102d046e00288ae81e3001444e40c7800a25aa056c00513a50296002892c811b00144444083800a213a03ac005110d01be002883e80d700144974065800a219a026c005105500f600287d28067001440a800500660a740264033800a00cc0db89c0806700140018091110e021c0f3826f00d630042d686470b3e2fec158829d008a00cc496403b860200f2016c2b1005e0994133802c806b001444484ad110d00b60028003005a004c03a8035036e0f141e68a51011a10b2016c0050006004c03a8035056206dc63f83cd08622942011c0cd00e1006e21a80128023032c11c802c800b00440028065005e004401182b1036e142c00d8c03058a0ec45c3845f010618b200dc065005e00441588255036e008c00d8b87023a074c01d82cf123d004614e82a30022019405281050c9a18c42db85a1000601bc15340a58ab20042032c065003602b4052829d0fcd029600d8011014a0a443e040ad803602b43ee40a580ca029400d82a3122e02b615880c6814b104400480650372031c00d82a30fb90196008801b01e21ce2008c00300361f3c01780030022006c04884ad14860b6412a82c518060b244534055887a02b201dc64d0c5e2e6c275801b00762f2420c843b023a15545e7403d8866004a00dc01b0079013e0c68b14807b000c01e804f0c9a18c430980650021013e361803d809e000c40d805509d600f41518740809f000c326862f1736013c00882c909d630c4048404f8c9a18c42db85a100de013c05281e70f761f0c08d87c4809f000c3268631076e013c4f58090809f0294001864d0c62184c2858473009e0242052c0030c9a18c42d083b7188611dc26b827d012102360ac816f006a02342188bce810f21fc04389630006235c164826f1392022c4e5408790fe0b7c04389230006235c13689cb014a2722043c29d12c50136167892c806f013410a8087006d016e02d874a822b045415a877d024a002400188a112860a040f38842824b000c4508943022a00bc5a582a5021a239c5298842822b252c4a1800311421b0c42141119696043206dc4fd052d024e0f3819c80ff01fc04a404f80e21edc10b8bf68047008c002402d872201ea011c0090552008c158802d08222efc31885a1009e03c43a5802f036e04443d4404f94c22ecc3ee402b836e00aa011c02f055200b446a8023036e074c0484023855200b43e7401380260ad40278023012623a400188a304da1dfc08a893f155216b406d41158126008c00985db1299024e15980128047000c0118093009e2242049c02300062324410809100c709c4052402380460ad40094023805e008c027890f00260454082802315d600e4081805f0836018c4ca40238126045400981e7005e049c1408009084604941528022824f004c04981e7022a2d2c1408008824b040c3194023812624540118910822f09b416685a2812700bc02788330d52045400985db0126217a08ac7470f4628943d040ef81960422027c2a50027013c00980ef022a045c422886d023712b463a4117809e004c361894f144626aa08ac0ef009e004c00188a30122288c41040ef81de000c46440ef81de013a009c11510d600bc00981150006231402781b7022226aa08ac01b009d044632686310b6e15641a88260806713dc1678c9501b6190c28e80330529013e4d788710006232c1378a671365004e02780131011040e166859f0b422e6c2e1822d08f60b8a009c2b500261cda053c30b0011013e00987370546) (ReplayFast.packedGroup 6 0x136c254800108c6125c086401b8b4e15942cf85ed024613f41f5813f02a100660178103176500360008033095e12cc49540018006003400084af00f50036004800100060134007800d059a12bc23e88c3005e048c094811d005608dc21d85c505c6069422e845f004a01fc57a400d8002000c257804d001200bc055828d001e00bc4618123059a1024074803b15c50006000800d0052119413684f30d062f4c2cf83db17650036013805f00360004232826d097612bc25e84f3059a00646158031003a170c2ae83e300120032013c00104da12f401a82cd174a009c2d685af0b421714314802d05c100d6000846504da13cc16782930b5a1574014c3bd0015006e5298001895e0004043400b8112002601e802e80030004136800b00122e92005c2cd04da12ec25e84f308fe006c2dc85b7049a16bc2e18c2b05c63024005401b89e612f425d800100be11fc0148c470036088c5ec401b887609b4321865102d2170c2ae83bb003500a6136827d022e186c543868b0b3e062c12d852d07c60422005c2cd04da16e42de85b7049a180432785c31766038c11682e300a60b82004c5ad0b5e16842db85c502150006257808704da12bc25e84f3059a002402e80010016025c294861b0b5e07bc2e2857d047a0b82004c4af096600a44d18093059a09b425d84bd09e600645d28c2b08fe07ec2418119006210ec0ca801d0b8617142d0855d0baa09fc31483bb01c6010c0f783fb0af2100c0758be301f203ec06f806d05e2002200ec2e3003a0b82014c26d096612ec25784bd09e600a2018c6f9003a2f62014c04d059a1ec4390801915fd003604482cd04da12bc00682e10b86168413f804d020a1e72006c08909e612f425784bb059a294c006805f003230ac0fd846504da12cc00e82e30df2170c0ca85a10b6e157413f80e30ad900760c48106803314d42d7864f0b8a147c17180dd05c10036232826d059a13cc01382930132062c2d885af0c1e171424582e100c2041a003c0330146059400380c70106034406c808d0172003400c81d702c603540528453006a02fc01489d7003a014404d401d800607d400e4029811a028c0b28007010602e406a80a508a600d4063820b0986126200ec0330006130c089821d003a038455d810f02722ae200ec11314e6322455a400d811a028c0b28007010602e406c80d5014a114c01a803308fa0034014820d0426084406b80d300272d0c5408b3900d22d82003c0a3005e114c22b801d000e00c40094007805e00cc01d801d0146115c052808d017205940e180bf0052001c0248213042200dc02d8b6f02822daa01bc03b044e02ec5b4403182ee0e0200ec37f011a00bc05c80a302ca000c56d8bcd011a00bc05c80310146058c00e808f043a091401b401d811a00bc05c80a308ae058c0b28033014a01040d2801d0416015405780e4803b000c01881f515b600dc0fb81690066000c01f801d0176019417185c30b8216dc5cd85df0122206451d8828801b0594006804901ce00a2032c07500ce01bc032826d010900fe01d800f017a29cc32a806a805b119401f81e503d6032c01681e7059a09b427b809f00be14a405085ad07a6157204fc0cb007e062c13680f3013e2cfc2bb86470c9206ac2d085af016100b60c5826d09ee0e441b786470c9216842ae85af176630ac09e802c807f1194166826d09ee2a1c116862703ba1be40f281eb0c8e062406585a117663024016c03f0ae1004608b8a870c361e94345818b00ba0042014c0290059039e0e1801281cb0d4c24c40e1859e039a051c08d014502fe0468470805b00b45bd405b814e02fa002c05b0009007e00f814281b3007c60a400d803e003205bc01f016d035600f815e81a7007c24a40c7803e19a205fc01f191902f600f8b2e8177007c64540b9968a001205acb3d000902b65a580048157108c00240a588360012051c5170009027628a8004812b140c00240938a020012046c4ff0009022e00f88f08113007c08a4087803e2582041c01f037d020600f878080fb007c3c3407b803e22b203cc01f114d01de00f878280eb007c4164073803e222a038c01f11d901be00f881a80d7007c3a04067803e2132032c01f1095018e00285db0221015600f80ba809f0b340698606809b0ad40024045803e0b2460b4041976e05ac22f403d8bb60012012c005054a0ad40408bb7004900ee00f82d6806b070c01d833080670a940024029805228fc0a08a46805b2e0c09f8a4a805304d409c8b7680471cfc0f38772803f007c0174005805e007c0024015877a13d429640058066000c0148063002a119c0024015802a008c2568095020a0a8c02240298066008c001804d04de02d40168029005d00b60328005077a13d42338074805302d4001804d002a0a8c04380ad017e036400d402381ca0494019827b011a30fc0978004802b04ac011826f007a0054035808d006601cc0024015804609bc095801500de022c052401584de04ac01e802d0052097412c825f18ce049c00a8033006a019c0518085009e01da00ac4f7002a12bc323864900ee16842d785f1030e2bac5d98c2b00f60f5c02a85d2807b0494041808b006500b633680328047000c011402989ee17045cd8c310065008e038811b01e2008c02684f70081007e158801e804f09b427b863e804b03b400d401f80fa)) (q (ReplayFast.packedGroup 4 0x24200cc00300020064017803d0172025400d840900c6022400e888e803702e404a80ab007a2af40ab8af9002e006c0918063003b030c40f401b815a206444b800d004202d200cc02f0066006405b82470006000409d803d026e006c03c8895028e22f200dc0010276029c0228b6915b62ad200cc0030066000400c8079112a20945c08090803304cc0008003006604ec00d8adb155a2af40178025007a006454a401b814e000455b8b650012000c019815715da006600b825d0095005e001803300e6048c044400b88fa003408e8afd18a62bd2000c0330016000403a808b02a601c200ac02501d1002e00a800b0012000401986a510620ef420484f504f604ec4ee82c9180e00ec0d2859f156a2dc406083b30b2a055c04e8463038e011a00ac001006620f41648057042e24aa005c4cd019d0006000859f15d5000627b800104da16ac2f6800b005e00f4044801502462bfc06d83bd15520fa416982d1039a0fac2b0843d0902053c0a880c501ed002e0008409001500065d9859f0b4216ac2e1800118560b3400b40019766169c2f4859f0b5609b400083dd09a20ef42948bb30b42170c2cf85ab173630ac01c822d06de0b3408f839104820b8407782e2800300bc01e8bb30b3e2e6c2d4826d07a2006404e80ab003600e427b836f03ee) (q (ReplayFast.packedGroup 3 0x1c0828000800f001c0198044800f00041eb8019051a00ec003802f015604ec0058019051a00240b581a515c6048c00b88c30c0e018a005c02f016a001e00c8007024600bc01e813b051a005401d8ae4800f00bc01e8133000e04ec00c828d000203f4461800b002a04ec080821304220834024803b0025002e00e8088800f0064017803d000e006c0d2800b001a007c02c810c8017001c0d2800b16c6007a005c13b051a05ac0d2800b0c0e0222005c1230015006e46d88c3001a0474091814518a90066017803d0066206444d8073150a097406687348003000400c8003105200cc059801b0012230a00dc07b0152) (ReplayFast.packedGroup 2 0x26802f0002000c0078005010209bc0358a4f00ee02b4053814c800b0004001800f000e0014019802301921cfa002c2cd000a18d40044005800a02b41d880ab009e1d32004c74b17021ea2003c0010006003c00380330eed001e3d5807d0ea2079c00840018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17871 : (runProg 6 (evenMask 217) (s17871,get4 s17871 0) p17871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h42 h46 h52 h63 h64 h84 h92 h93 h102 h106 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u117 := (R u126 (R u118 (R u102 Z2806 102) 118) 126)
  have u120 := (R u126 (R u118 (R u102 Z2812 102) 118) 126)
  have u114 := (R u126 (R u118 (R u102 Z2815 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2818 102) 118) 126)
  have good : Claims4 f s17871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5030 u14 14) u45 45) u114 114),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z940 u20 20),(R (R Z6762 u52 52) u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2241,Z3763⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5303 u86 86) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z7007 u52 52) u116 116),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2629,(R Z4058 u14 14)⟩,⟨⟨(R u42 Z450 42),(R Z5451 u120 120),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u65 Z1700 65),Z7309,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z3047 121),Z4506⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5689 u48 48) u117 117),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R u102 Z1972 102) u110 110),Z7824,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z3500,(R Z4832 u114 114)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5200 u45 45) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),Z6815,(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,Z2277,Z3829⟩,⟨⟨(R u71 Z318 71),Z5343,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u92 Z1427 92),Z7084,(R u92 Z1427 92),(R u92 Z1427 92)⟩,(R (R Z2740 u54 54) u61 61),(R Z4191 u86 86)⟩,⟨⟨Z500,(R (R Z5496 u114 114) u120 120),Z500,Z500⟩,⟨Z1782,Z7471,Z1782,Z1782⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4709 u117 117) u120 120)⟩,⟨⟨(R u71 Z746 71),(R Z5807 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2030,Z3564,(R (R Z4877 u45 45) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5235 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),Z6862,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2423 u45 45) u48 48),Z3875⟩,⟨⟨(R u7 Z336 7),(R Z5386 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z7181,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4287 u48 48)⟩,⟨⟨Z550,(R Z5618 u48 48),Z550,Z550⟩,⟨Z1823,Z7601,Z1823,Z1823⟩,Z3359,(R Z4771 u86 86)⟩,⟨⟨Z809,(R (R Z5848 u48 48) u117 117),Z809,Z809⟩,(R u57 (R u42 Z2093 42) 57),Z3614,(R (R (R Z4931 u14 14) u86 86) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5279 u86 86) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1203 u20 20),Z6921,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2506 u110 110) u128 128),Z3986⟩,⟨⟨(R u1 Z392 1),(R Z5413 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7244,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2957 121),Z4362⟩,⟨⟨(R u92 Z589 92),(R (R Z5640 u114 114) u120 120),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R Z1868 u116 116),(R (R Z7703 u52 52) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3433,Z4794⟩,⟨⟨Z864,Z6723,Z864,Z864⟩,Z2198,Z3696,(R (R Z4963 u14 14) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5034 u14 14) u45 45),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u92 (R u84 Z998 84) 92),Z6790,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,(R u42 Z2246 42),Z3780⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5310 u86 86) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 Z1328 92),Z7038,(R u92 Z1328 92),(R u92 Z1328 92)⟩,(R Z2635 u52 52),(R Z4064 u14 14)⟩,⟨⟨Z472,(R Z5478 u120 120),Z472,Z472⟩,⟨(R u42 Z1720 42),Z7418,(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R u121 Z3060 121),Z4602⟩,⟨⟨(R u7 Z710 7),(R (R Z5694 u114 114) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1987 7),(R (R Z7832 u52 52) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3519,Z4836⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5205 u86 86) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R (R Z6827 u52 52) u116 116),Z1088,Z1088⟩,(R Z2289 u106 106),Z3837⟩,⟨⟨(R u71 Z322 71),Z5347,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z7114,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,Z2825,(R (R Z4221 u45 45) u86 86)⟩,⟨⟨Z515,Z5501,Z515,Z515⟩,⟨Z1794,(R (R Z7488 u52 52) u116 116),Z1794,Z1794⟩,Z3321,(R Z4716 u117 117)⟩,⟨⟨Z775,(R (R (R Z5819 u45 45) u48 48) u117 117),Z775,Z775⟩,(R (R Z2056 u38 38) u48 48),Z3570,(R (R Z4890 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5241 u86 86) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1165 71),(R (R Z6872 u52 52) u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2432,Z3883⟩,⟨⟨(R u7 Z341 7),(R (R Z5394 u45 45) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z7200 u52 52) u116 116),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4301 u120 120)⟩,⟨⟨Z557,(R Z5622 u120 120),Z557,Z557⟩,⟨Z1831,Z7615,Z1831,Z1831⟩,Z3382,(R (R Z4777 u48 48) u86 86)⟩,⟨⟨(R u1 Z819 1),(R (R Z5858 u114 114) u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,(R u121 Z2125 121),Z3619,(R Z4937 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5285 u45 45) u48 48) u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1232 u86 86) u120 120),Z6950,(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,(R u57 Z2515 57),(R Z4018 u45 45)⟩,⟨⟨(R u1 Z402 1),(R Z5435 u45 45),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u92 Z1638 92),Z7267,(R u92 Z1638 92),(R u92 Z1638 92)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4442 u48 48)⟩,⟨⟨Z599,(R (R Z5647 u117 117) u120 120),Z599,Z599⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z7774 u52 52) u116 116),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,Z3443,Z4800⟩,⟨⟨Z883,Z6733,Z883,Z883⟩,Z2212,Z3713,(R (R Z4987 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5049 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z6797,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,(R u42 Z2256 42),Z3801⟩,⟨⟨(R Z270 u38 38),(R Z5319 u45 45),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1358,Z7046,Z1358,Z1358⟩,Z2656,(R (R Z4089 u14 14) u45 45)⟩,⟨⟨(R Z488 u106 106),(R Z5483 u45 45),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u102 Z1751 102),(R (R Z7442 u52 52) u116 116),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4639 u45 45) u120 120)⟩,⟨⟨(R u7 Z720 7),(R Z5703 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1997 7),(R (R Z7851 u52 52) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3530,(R Z4845 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5213 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6835,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2334,Z3859⟩,⟨⟨(R u71 Z327 71),Z5354,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z7140,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R u63 Z2834 63),(R Z4246 u86 86)⟩,⟨⟨Z540,Z5589,Z540,Z540⟩,⟨Z1813,Z7513,Z1813,Z1813⟩,Z3335,(R (R Z4734 u14 14) u86 86)⟩,⟨⟨Z796,(R (R (R Z5832 u45 45) u117 117) u120 120),Z796,Z796⟩,(R u102 Z2067 102),Z3577,(R (R Z4898 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5249 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),(R (R Z6881 u52 52) u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2485,Z3895⟩,⟨⟨(R u71 Z362 71),(R Z5401 u48 48),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u63 Z1571 63),(R (R Z7213 u52 52) u116 116),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u57 Z2940 57),Z4307⟩,⟨⟨(R Z570 u28 28),(R (R Z5628 u45 45) u117 117),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1844 u52 52),Z7634,(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3388,(R (R Z4781 u86 86) u120 120)⟩,⟨⟨(R u1 Z828 1),(R Z5866 u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,(R u46 (R u42 Z2141 42) 46),Z3649,(R (R Z4948 u14 14) u117 117)⟩⟩,⟨⟨⟨Z163,(R (R Z5290 u45 45) u86 86),Z163,Z163⟩,⟨(R u57 (R u29 Z1248 29) 57),Z6968,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,(R u121 Z2548 121),Z4030⟩,⟨⟨(R u65 Z422 65),(R Z5439 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1668 1),Z7273,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u57 Z3022 57),(R Z4458 u120 120)⟩,⟨⟨Z632,Z5675,Z632,Z632⟩,⟨(R u102 Z1951 102),(R (R Z7792 u52 52) u116 116),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3469,(R Z4806 u48 48)⟩,⟨⟨(R u84 Z892 84),Z6745,(R u84 Z892 84),(R u84 Z892 84)⟩,Z2222,Z3719,(R (R Z4994 u14 14) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5193 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,Z6811,Z1046,Z1046⟩,Z2273,Z3809⟩,⟨⟨(R u7 Z306 7),(R Z5323 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1393,Z7070,Z1393,Z1393⟩,(R Z2662 u116 116),(R (R Z4108 u14 14) u117 117)⟩,⟨⟨Z493,(R (R Z5491 u48 48) u120 120),Z493,Z493⟩,⟨Z1768,Z7465,Z1768,Z1768⟩,(R u63 Z3231 63),(R Z4666 u48 48)⟩,⟨⟨(R u71 Z736 71),(R Z5800 u48 48),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u71 Z2019 71),Z3546,(R Z4870 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5217 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1139 7),(R (R Z6854 u52 52) u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2346 u110 110) u125 125),Z3863⟩,⟨⟨(R u71 Z331 71),(R Z5360 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u29 Z1461 29),(R (R Z7156 u52 52) u116 116),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R u63 Z2840 63),Z4266⟩,⟨⟨Z545,(R Z5594 u117 117),Z545,Z545⟩,⟨Z1818,(R (R Z7537 u52 52) u116 116),Z1818,Z1818⟩,Z3351,(R (R Z4745 u14 14) u114 114)⟩,⟨⟨Z803,(R (R (R Z5840 u48 48) u114 114) u120 120),Z803,Z803⟩,(R Z2081 u120 120),Z3593,(R (R Z4922 u14 14) u86 86)⟩⟩,⟨⟨⟨Z88,(R (R Z5254 u86 86) u117 117),Z88,Z88⟩,⟨Z1191,Z6905,Z1191,Z1191⟩,(R (R Z2501 u110 110) u128 128),(R Z3974 u14 14)⟩,⟨⟨(R u71 Z367 71),(R Z5408 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z7225 u52 52) u116 116),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u57 Z2947 57),(R Z4342 u48 48)⟩,⟨⟨(R u92 Z578 92),(R (R Z5635 u48 48) u120 120),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1859,(R (R Z7658 u52 52) u116 116),Z1859,Z1859⟩,Z3424,Z4790⟩,⟨⟨(R u65 Z849 65),Z6717,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u42 Z2151 42),Z3665,(R (R Z4958 u14 14) u45 45)⟩⟩,⟨⟨⟨Z189,(R (R Z5296 u48 48) u86 86),Z189,Z189⟩,⟨(R u121 Z1271 121),Z6983,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2585 u54 54) u58 58),(R Z4038 u120 120)⟩,⟨⟨(R u65 Z431 65),(R Z5446 u45 45),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),(R (R Z7288 u52 52) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3032 57),(R Z4486 u48 48)⟩,⟨⟨Z683,(R (R Z5683 u45 45) u117 117),Z683,Z683⟩,⟨(R u118 (R u102 Z1962 102) 118),Z7809,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,Z3488,Z4811⟩,⟨⟨Z928,Z6751,Z928,Z928⟩,Z2237,Z3753,(R Z5000 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5031 u14 14) u45 45),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z947 84),Z6780,(R u84 Z947 84),(R u84 Z947 84)⟩,Z2242,Z3775⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5305 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7011,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2632,(R Z4059 u14 14)⟩,⟨⟨(R u42 Z455 42),Z5452,(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R u65 Z1704 65),Z7398,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z3048 121),(R Z4594 u48 48)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5690 u48 48) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u7 Z1981 7),(R (R Z7825 u52 52) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3501,Z4833⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5201 u48 48) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,(R (R Z6816 u52 52) u116 116),Z1077,Z1077⟩,Z2285,Z3830⟩,⟨⟨(R u71 Z319 71),(R Z5344 u45 45),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z7100,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,(R (R Z2741 u54 54) u61 61),(R Z4192 u86 86)⟩,⟨⟨Z503,(R Z5497 u114 114),Z503,Z503⟩,⟨Z1787,(R (R Z7472 u52 52) u116 116),Z1787,Z1787⟩,Z3317,(R (R Z4711 u117 117) u120 120)⟩,⟨⟨(R u71 Z749 71),(R (R Z5811 u117 117) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2036,Z3566,(R (R Z4879 u45 45) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5238 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1149 7),Z6864,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2428,Z3880⟩,⟨⟨(R u7 Z337 7),(R Z5387 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u29 Z1473 29) u61 61),Z7189,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4291 u114 114)⟩,⟨⟨Z551,(R Z5619 u114 114),Z551,Z551⟩,⟨Z1825,(R (R Z7603 u52 52) u116 116),Z1825,Z1825⟩,Z3372,(R Z4772 u86 86)⟩,⟨⟨Z810,(R (R Z5854 u114 114) u120 120),Z810,Z810⟩,(R u57 Z2097 57),Z3615,(R (R (R Z4933 u14 14) u86 86) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5280 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1205 u20 20),Z6935,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2507,Z3990⟩,⟨⟨(R u1 Z396 1),(R Z5415 u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7261,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2961 121),Z4363⟩,⟨⟨Z590,(R Z5641 u114 114),Z590,Z590⟩,⟨(R Z1869 u116 116),Z7707,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3434,(R Z4795 u117 117)⟩,⟨⟨Z871,Z6728,Z871,Z871⟩,Z2202,Z3707,(R (R Z4983 u14 14) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5040 u14 14) u48 48),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z6791 u52 52) u116 116),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,Z2250,Z3783⟩,⟨⟨Z247,Z5314,Z247,Z247⟩,⟨(R (R Z1339 u94 94) u122 122),Z7041,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R Z2637 u52 52),(R Z4074 u14 14)⟩,⟨⟨Z478,Z5479,Z478,Z478⟩,⟨(R u42 Z1726 42),Z7420,(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z3071,Z4614⟩,⟨⟨(R u7 Z714 7),(R (R Z5695 u114 114) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1990 7),(R (R Z7835 u52 52) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3521,Z4840⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5206 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6830,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R Z2291 u106 106),Z3841⟩,⟨⟨(R u71 Z324 71),(R Z5348 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u92 Z1432 92),Z7119,(R u92 Z1432 92),(R u92 Z1432 92)⟩,Z2826,(R (R Z4226 u48 48) u86 86)⟩,⟨⟨Z519,(R (R Z5503 u117 117) u120 120),Z519,Z519⟩,⟨Z1797,Z7503,Z1797,Z1797⟩,Z3326,(R Z4722 u120 120)⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R (R Z5824 u45 45) u114 114) u117 117),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,(R u102 Z2057 102),Z3572,(R (R Z4891 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5243 u86 86) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1167 71),(R (R Z6876 u52 52) u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2434,Z3884⟩,⟨⟨(R u7 Z342 7),(R Z5395 u45 45),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1559,Z7203,Z1559,Z1559⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4303 u120 120)⟩,⟨⟨Z561,Z5623,Z561,Z561⟩,⟨Z1833,(R (R Z7616 u52 52) u116 116),Z1833,Z1833⟩,Z3384,(R (R Z4778 u86 86) u114 114)⟩,⟨⟨(R u1 Z823 1),(R (R Z5860 u114 114) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2126 121),Z3620,(R Z4939 u14 14)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5286 u45 45) u86 86) u114 114),Z141,Z141⟩,⟨Z1235,Z6955,Z1235,Z1235⟩,(R u57 Z2518 57),(R Z4022 u48 48)⟩,⟨⟨(R u65 Z415 65),(R Z5436 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 Z1649 92),Z7269,(R u92 Z1649 92),(R u92 Z1649 92)⟩,(R u63 (R u57 Z3019 57) 63),Z4450⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z5648 u117 117),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u102 Z1899 102),(R (R Z7780 u52 52) u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3445,Z4801⟩,⟨⟨Z884,Z6736,Z884,Z884⟩,Z2213,Z3715,(R (R Z4988 u14 14) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5051 u14 14) u117 117) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z6804 u52 52) u116 116),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,(R u42 Z2257 42),Z3803⟩,⟨⟨(R u102 Z291 102),(R Z5320 u48 48),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1363 u28 28),Z7049,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2659,(R (R Z4092 u14 14) u45 45)⟩,⟨⟨(R Z489 u106 106),(R (R Z5484 u45 45) u117 117),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z7459 u52 52) u116 116),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4650 u48 48) u114 114)⟩,⟨⟨(R u7 Z722 7),(R Z5705 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u71 Z2010 71),Z3531,(R Z4846 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5214 u45 45) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R (R Z6837 u52 52) u116 116),Z1129,Z1129⟩,(R (R Z2342 u110 110) u125 125),Z3860⟩,⟨⟨(R u71 Z328 71),(R Z5355 u45 45),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z7141,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,(R u63 Z2836 63),(R Z4247 u86 86)⟩,⟨⟨Z541,(R Z5590 u45 45),Z541,Z541⟩,⟨Z1814,Z7518,Z1814,Z1814⟩,Z3337,(R Z4736 u14 14)⟩,⟨⟨Z797,(R (R Z5833 u45 45) u117 117),Z797,Z797⟩,(R u102 Z2069 102),Z3579,(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5250 u45 45) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1177,(R (R Z6883 u52 52) u116 116),Z1177,Z1177⟩,Z2487,(R Z3899 u14 14)⟩,⟨⟨(R u71 Z363 71),(R (R Z5404 u114 114) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u63 Z1572 63),Z7220,(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u57 Z2941 57),Z4318⟩,⟨⟨(R Z571 u28 28),(R (R Z5629 u45 45) u120 120),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1846,Z7639,Z1846,Z1846⟩,Z3390,(R Z4782 u86 86)⟩,⟨⟨(R u65 Z843 65),(R (R Z5869 u117 117) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u46 (R u42 Z2143 42) 46),Z3651,(R Z4950 u14 14)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5292 u48 48) u86 86) u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1250 57),Z6973,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2570,(R Z4033 u117 117)⟩,⟨⟨(R u65 Z424 65),(R Z5440 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1672 1),Z7275,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u63 (R u57 Z3029 57) 63),Z4462⟩,⟨⟨(R Z646 u93 93),(R Z5676 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u118 (R u102 Z1953 102) 118),(R (R Z7796 u52 52) u116 116),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,Z3470,(R Z4807 u114 114)⟩,⟨⟨(R u84 Z904 84),(R (R Z6746 u52 52) u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2223,Z3722,(R (R Z4995 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5195 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1070 u86 86) u93 93),Z6812,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,Z2274,Z3823⟩,⟨⟨(R u7 Z314 7),(R Z5324 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z7078,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,(R Z2663 u116 116),(R Z4113 u14 14)⟩,⟨⟨Z496,(R Z5492 u48 48),Z496,Z496⟩,⟨Z1770,(R (R Z7466 u52 52) u116 116),Z1770,Z1770⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4683 u114 114) u120 120)⟩,⟨⟨(R u71 Z739 71),(R Z5802 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u71 Z2021 71),Z3547,(R Z4872 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5218 u86 86) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),Z6857,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2401,Z3864⟩,⟨⟨(R u71 Z332 71),Z5361,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R Z7165 u52 52) u116 116),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,(R u63 Z2842 63),Z4267⟩,⟨⟨Z546,(R Z5595 u120 120),Z546,Z546⟩,⟨Z1819,Z7539,Z1819,Z1819⟩,Z3352,(R Z4749 u14 14)⟩,⟨⟨Z805,(R (R Z5841 u48 48) u114 114),Z805,Z805⟩,Z2083,Z3594,(R (R Z4924 u14 14) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5255 u86 86) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1196,Z6906,Z1196,Z1196⟩,(R Z2502 u110 110),(R Z3976 u14 14)⟩,⟨⟨(R u71 Z368 71),(R Z5409 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1604 u127 127),Z7227,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4345 u114 114)⟩,⟨⟨(R u92 Z582 92),(R Z5636 u48 48),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R Z1865 u116 116),Z7659,(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z3425,(R Z4791 u45 45)⟩,⟨⟨(R u65 Z854 65),Z6718,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u46 (R u42 Z2154 42) 46),Z3670,(R (R Z4959 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5299 u86 86) u114 114) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1288,Z6988,Z1288,Z1288⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4041⟩,⟨⟨Z436,(R Z5447 u48 48),Z436,Z436⟩,⟨(R u65 Z1694 65),(R (R Z7290 u52 52) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3033 57),(R Z4490 u114 114)⟩,⟨⟨Z689,(R (R Z5684 u45 45) u120 120),Z689,Z689⟩,⟨(R u102 Z1963 102),(R (R Z7810 u52 52) u116 116),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3489,Z4826⟩,⟨⟨Z932,Z6753,Z932,Z932⟩,Z2238,Z3754,(R (R Z5021 u14 14) u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5032 u14 14) u45 45) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z950 84),Z6787,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u42 Z2244 42),Z3776⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5307 u86 86) u117 117) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 Z1316 92),(R (R Z7020 u52 52) u116 116),(R u92 Z1316 92),(R u92 Z1316 92)⟩,Z2633,(R Z4060 u14 14)⟩,⟨⟨(R u42 Z456 42),(R Z5475 u114 114),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1706,(R (R Z7409 u52 52) u116 116),Z1706,Z1706⟩,(R u121 Z3058 121),(R Z4598 u114 114)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5691 u48 48),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u7 Z1984 7),(R (R Z7828 u52 52) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3505,(R Z4834 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5202 u86 86) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,Z6818,Z1079,Z1079⟩,Z2286,Z3833⟩,⟨⟨(R u71 Z320 71),(R Z5345 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z7104,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,(R (R Z2743 u54 54) u61 61),(R Z4196 u86 86)⟩,⟨⟨Z512,(R Z5499 u117 117),Z512,Z512⟩,⟨Z1788,(R (R Z7481 u52 52) u116 116),Z1788,Z1788⟩,Z3318,(R Z4714 u117 117)⟩,⟨⟨Z758,(R Z5812 u117 117),Z758,Z758⟩,Z2049,Z3568,(R Z4887 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5239 u45 45) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1158 71),Z6865,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2429,Z3881⟩,⟨⟨(R u7 Z339 7),(R (R Z5391 u45 45) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1553,Z7195,Z1553,Z1553⟩,(R (R Z2876 u120 120) u127 127),(R Z4297 u117 117)⟩,⟨⟨Z553,Z5620,Z553,Z553⟩,⟨Z1827,Z7607,Z1827,Z1827⟩,Z3373,(R Z4775 u86 86)⟩,⟨⟨(R u1 Z814 1),(R Z5855 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2121 121),Z3616,(R (R (R Z4934 u14 14) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5281 u86 86) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1213 84),Z6943,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u57 Z2509 57),Z4002⟩,⟨⟨(R u1 Z398 1),Z5431,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z7263 u52 52) u116 116),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u121 Z2962 121),Z4422⟩,⟨⟨(R u92 Z591 92),(R Z5643 u117 117),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R Z1870 u116 116),(R (R Z7710 u52 52) u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3437,(R Z4796 u120 120)⟩,⟨⟨Z873,(R (R Z6729 u52 52) u116 116),Z873,Z873⟩,Z2207,Z3708,(R (R Z4984 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5043 u14 14) u114 114) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z6794,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,Z2251,Z3784⟩,⟨⟨(R Z268 u14 14),Z5315,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1341,Z7042,Z1341,Z1341⟩,Z2651,(R Z4086 u14 14)⟩,⟨⟨Z483,(R (R Z5481 u45 45) u48 48),Z483,Z483⟩,⟨(R u42 Z1732 42),(R (R Z7421 u52 52) u116 116),(R u42 Z1732 42),(R u42 Z1732 42)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4622 u45 45) u48 48)⟩,⟨⟨(R u7 Z716 7),(R Z5696 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1993 7),(R (R Z7844 u52 52) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3522,(R Z4842 u48 48)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5209 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6831,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R Z2292 u106 106),Z3854⟩,⟨⟨(R u71 Z325 71),(R Z5349 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z7126 u52 52) u116 116),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,(R u63 Z2827 63),(R (R Z4239 u86 86) u117 117)⟩,⟨⟨Z529,(R Z5504 u117 117),Z529,Z529⟩,⟨Z1799,Z7508,Z1799,Z1799⟩,Z3327,(R Z4723 u120 120)⟩,⟨⟨Z788,(R (R (R Z5825 u45 45) u114 114) u120 120),Z788,Z788⟩,(R u102 Z2058 102),Z3574,(R Z4892 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5244 u86 86) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1169 71),(R (R Z6879 u52 52) u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2438,Z3885⟩,⟨⟨(R u7 Z344 7),(R (R Z5399 u48 48) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u63 Z1560 63),Z7204,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4304 u120 120)⟩,⟨⟨Z564,(R (R Z5625 u45 45) u48 48),Z564,Z564⟩,⟨Z1836,Z7624,Z1836,Z1836⟩,Z3385,(R Z4779 u86 86)⟩,⟨⟨(R u1 Z825 1),(R (R Z5863 u117 117) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u121 Z2128 121),Z3642,(R (R Z4944 u14 14) u45 45)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5288 u45 45) u86 86) u117 117),Z159,Z159⟩,⟨(R u57 Z1239 57),(R (R Z6957 u52 52) u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u57 Z2522 57),(R Z4026 u114 114)⟩,⟨⟨(R u65 Z418 65),(R Z5437 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z7270 u52 52) u116 116),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u57 Z3020 57),(R Z4453 u117 117)⟩,⟨⟨Z626,(R Z5650 u120 120),Z626,Z626⟩,⟨(R u102 Z1902 102),(R (R Z7785 u52 52) u116 116),(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3446,Z4804⟩,⟨⟨(R Z885 u20 20),Z6739,(R Z885 u20 20),(R Z885 u20 20)⟩,Z2217,Z3716,(R Z4989 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5052 u14 14) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6807,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u42 Z2258 42),Z3805⟩,⟨⟨(R Z294 u86 86),(R Z5321 u114 114),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1364 u28 28),(R (R Z7051 u52 52) u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2660 u116 116),(R (R Z4096 u14 14) u48 48)⟩,⟨⟨(R Z490 u106 106),(R (R Z5485 u45 45) u120 120),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1765,Z7461,Z1765,Z1765⟩,(R u92 Z3107 92),(R Z4654 u48 48)⟩,⟨⟨(R u7 Z723 7),(R (R Z5790 u45 45) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u71 Z2012 71),Z3534,Z4847⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5215 u48 48) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),Z6849,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2344 u110 110) u125 125),Z3861⟩,⟨⟨(R u71 Z329 71),(R Z5357 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z7143 u52 52) u116 116),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,Z2837,(R Z4248 u86 86)⟩,⟨⟨Z543,(R Z5591 u48 48),Z543,Z543⟩,⟨Z1815,(R (R Z7520 u52 52) u116 116),Z1815,Z1815⟩,Z3339,(R Z4739 u14 14)⟩,⟨⟨Z799,(R (R Z5835 u45 45) u120 120),Z799,Z799⟩,(R u102 Z2071 102),Z3589,(R Z4901 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5251 u48 48) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,(R (R Z6899 u52 52) u116 116),Z1182,Z1182⟩,Z2489,(R Z3947 u48 48)⟩,⟨⟨(R u71 Z364 71),(R (R Z5405 u114 114) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1600 u93 93),Z7222,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u57 Z2945 57),Z4322⟩,⟨⟨Z574,(R (R Z5632 u48 48) u114 114),Z574,Z574⟩,⟨Z1849,(R (R Z7641 u52 52) u116 116),Z1849,Z1849⟩,Z3413,Z4786⟩,⟨⟨(R u65 Z845 65),Z6713,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u46 (R u42 Z2147 42) 46),Z3654,(R Z4953 u14 14)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z5294 u48 48) u86 86) u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z6978,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4034 u117 117)⟩,⟨⟨(R u65 Z427 65),Z5441,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1675 1),(R (R Z7276 u52 52) u116 116),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u63 (R u57 Z3030 57) 63),Z4463⟩,⟨⟨(R Z651 u93 93),(R Z5677 u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u102 Z1954 102),Z7800,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3471,(R Z4809 u117 117)⟩,⟨⟨(R (R Z915 u86 86) u114 114),Z6747,(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,Z2224,Z3724,(R (R Z4998 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5196 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1072 u86 86) u117 117),Z6813,(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,Z2275,Z3826⟩,⟨⟨(R u7 Z316 7),Z5325,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z7080 u52 52) u116 116),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,(R Z2664 u116 116),(R Z4114 u14 14)⟩,⟨⟨Z497,(R Z5494 u114 114),Z497,Z497⟩,⟨Z1773,Z7467,Z1773,Z1773⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4686 u114 114)⟩,⟨⟨(R u71 Z740 71),(R (R Z5803 u114 114) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u71 Z2022 71),Z3550,(R Z4873 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5219 u86 86) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),Z6860,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u63 Z2418 63),Z3866⟩,⟨⟨(R u71 Z333 71),(R Z5384 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R Z7168 u52 52) u116 116),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,(R u63 Z2843 63),Z4278⟩,⟨⟨Z547,Z5596,Z547,Z547⟩,⟨Z1820,Z7541,Z1820,Z1820⟩,Z3353,(R Z4768 u86 86)⟩,⟨⟨Z806,(R Z5845 u48 48),Z806,Z806⟩,(R u57 (R u42 Z2086 42) 57),Z3596,(R (R Z4928 u14 14) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5256 u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1197,(R (R Z6915 u52 52) u116 116),Z1197,Z1197⟩,(R (R Z2503 u110 110) u128 128),(R Z3983 u86 86)⟩,⟨⟨(R u71 Z369 71),Z5410,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1605 u93 93) u127 127),Z7234,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u121 Z2955 121),(R Z4347 u114 114)⟩,⟨⟨(R u92 Z586 92),(R Z5638 u114 114),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1866,(R (R Z7680 u52 52) u116 116),Z1866,Z1866⟩,Z3428,(R Z4792 u48 48)⟩,⟨⟨(R u65 Z856 65),Z6719,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R u42 Z2160 42) u58 58),Z3689,(R (R Z4960 u14 14) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5300 u86 86) u114 114) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z6990 u52 52) u116 116),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2613,Z4042⟩,⟨⟨Z440,(R Z5448 u114 114),Z440,Z440⟩,⟨(R u65 Z1695 65),(R (R Z7292 u52 52) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3034 57),Z4494⟩,⟨⟨(R Z700 u110 110),(R Z5685 u45 45),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u118 (R u102 Z1966 102) 118),(R (R Z7813 u52 52) u116 116),(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,Z3491,Z4829⟩,⟨⟨Z935,Z6757,Z935,Z935⟩,Z2239,Z3756,(R (R Z5023 u14 14) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5033 u14 14) u45 45) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z952 84),Z6789,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u42 Z2245 42),Z3778⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5308 u86 86) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 Z1317 92),(R (R Z7034 u52 52) u116 116),(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R Z2634 u52 52),(R Z4062 u14 14)⟩,⟨⟨(R Z461 u14 14),Z5476,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1712,Z7416,Z1712,Z1712⟩,(R u121 Z3059 121),Z4601⟩,⟨⟨(R u7 Z707 7),(R Z5693 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1986 7),(R (R Z7830 u52 52) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3506,(R Z4835 u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5204 u86 86) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,Z6823,Z1082,Z1082⟩,Z2287,Z3835⟩,⟨⟨(R u71 Z321 71),(R Z5346 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 Z1430 92),Z7107,(R u92 Z1430 92),(R u92 Z1430 92)⟩,(R (R Z2744 u54 54) u61 61),(R Z4206 u86 86)⟩,⟨⟨Z514,(R Z5500 u120 120),Z514,Z514⟩,⟨Z1791,(R (R Z7484 u52 52) u116 116),Z1791,Z1791⟩,Z3319,(R Z4715 u117 117)⟩,⟨⟨Z764,(R Z5814 u120 120),Z764,Z764⟩,(R (R Z2052 u38 38) u48 48),Z3569,(R Z4889 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5240 u48 48) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1163 71),(R (R Z6867 u52 52) u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2431,Z3882⟩,⟨⟨(R u7 Z340 7),(R (R Z5393 u45 45) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u29 Z1554 29),Z7198,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2888,(R Z4299 u117 117)⟩,⟨⟨Z555,(R Z5621 u117 117),Z555,Z555⟩,⟨Z1829,Z7613,Z1829,Z1829⟩,Z3375,(R (R Z4776 u45 45) u86 86)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5857 u114 114) u117 117) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2123 121),Z3617,(R (R Z4935 u14 14) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5283 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1225 84),(R (R Z6944 u52 52) u116 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u57 Z2512 57),Z4014⟩,⟨⟨(R u1 Z401 1),Z5434,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7265,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2963 121),Z4434⟩,⟨⟨Z594,Z5645,Z594,Z594⟩,⟨Z1871,(R (R Z7716 u52 52) u116 116),Z1871,Z1871⟩,Z3439,Z4797⟩,⟨⟨Z882,Z6731,Z882,Z882⟩,Z2210,Z3712,(R (R Z4985 u14 14) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5044 u14 14) u114 114) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z6795,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,Z2252,Z3789⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z5318,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1355,Z7044,Z1355,Z1355⟩,Z2655,(R Z4088 u14 14)⟩,⟨⟨Z487,(R (R Z5482 u45 45) u114 114),Z487,Z487⟩,⟨(R u102 Z1739 102),(R (R Z7432 u52 52) u116 116),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4637 u45 45) u120 120)⟩,⟨⟨(R u7 Z719 7),(R (R Z5702 u117 117) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1995 7),(R (R Z7849 u52 52) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3527,(R Z4843 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5210 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6833,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R Z2294 u106 106),Z3858⟩,⟨⟨(R u71 Z326 71),Z5350,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z7137,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,(R u63 Z2830 63),(R Z4245 u86 86)⟩,⟨⟨Z535,(R Z5506 u120 120),Z535,Z535⟩,⟨Z1805,(R (R Z7510 u52 52) u116 116),Z1805,Z1805⟩,Z3333,(R Z4724 u120 120)⟩,⟨⟨Z794,(R (R Z5826 u45 45) u114 114),Z794,Z794⟩,Z2061,Z3575,(R Z4894 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5245 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1171 71),Z6880,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2440,Z3886⟩,⟨⟨(R u71 Z361 71),(R (R Z5400 u48 48) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z7208,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u57 Z2939 57),Z4306⟩,⟨⟨(R Z569 u28 28),(R (R Z5626 u45 45) u114 114),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1842 u52 52),(R (R Z7628 u52 52) u116 116),(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z3386,(R (R Z4780 u86 86) u117 117)⟩,⟨⟨(R u1 Z827 1),(R Z5864 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u46 (R u42 Z2137 42) 46),Z3645,(R (R Z4946 u14 14) u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5289 u45 45) u86 86) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z6964,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,(R u121 Z2547 121),(R Z4027 u114 114)⟩,⟨⟨(R u65 Z421 65),Z5438,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1663 1),Z7271,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3021 57),(R Z4455 u117 117)⟩,⟨⟨Z629,(R Z5674 u114 114),Z629,Z629⟩,⟨(R Z1923 u117 117),(R (R Z7789 u52 52) u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3447,(R Z4805 u45 45)⟩,⟨⟨(R Z887 u20 20),Z6744,(R Z887 u20 20),(R Z887 u20 20)⟩,Z2219,Z3718,(R Z4993 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5054 u14 14) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1032 29),Z6810,(R u29 Z1032 29),(R u29 Z1032 29)⟩,Z2262,Z3806⟩,⟨⟨(R u7 Z303 7),Z5322,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1365 u28 28),Z7069,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2661 u116 116),(R Z4102 u14 14)⟩,⟨⟨(R Z492 u106 106),(R (R Z5488 u48 48) u114 114),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1767,Z7463,Z1767,Z1767⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z4662 u48 48) u120 120)⟩,⟨⟨(R u71 Z733 71),(R (R Z5796 u48 48) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u71 Z2016 71),Z3545,(R Z4869 u48 48)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5216 u86 86) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),Z6852,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2345 u110 110) u125 125),Z3862⟩,⟨⟨(R u71 Z330 71),(R Z5359 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u92 Z1443 92),(R (R Z7150 u52 52) u116 116),(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R u63 Z2839 63),Z4263⟩,⟨⟨Z544,(R Z5592 u114 114),Z544,Z544⟩,⟨Z1816,Z7535,Z1816,Z1816⟩,Z3341,(R (R Z4743 u14 14) u45 45)⟩,⟨⟨Z800,(R (R (R Z5839 u48 48) u114 114) u117 117),Z800,Z800⟩,Z2074,Z3591,(R (R Z4921 u14 14) u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5252 u86 86) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1184,Z6903,Z1184,Z1184⟩,Z2498,Z3967⟩,⟨⟨(R u71 Z365 71),(R Z5406 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1601 u93 93) u127 127),Z7223,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u57 Z2946 57),Z4334⟩,⟨⟨(R u92 Z575 92),(R (R Z5634 u48 48) u117 117),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1853,Z7656,Z1853,Z1853⟩,Z3422,Z4787⟩,⟨⟨(R u65 Z847 65),Z6716,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u46 (R u42 Z2149 42) 46),Z3656,(R Z4954 u14 14)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z5295 u48 48) u86 86) u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u121 Z1270 121),(R (R Z6980 u52 52) u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4035 u117 117)⟩,⟨⟨(R u65 Z428 65),Z5445,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1677 1),(R (R Z7285 u52 52) u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4482 u45 45)⟩,⟨⟨Z680,Z5678,Z680,Z680⟩,⟨(R u118 (R u102 Z1956 102) 118),(R (R Z7801 u52 52) u116 116),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,Z3472,(R Z4810 u120 120)⟩,⟨⟨Z917,Z6749,Z917,Z917⟩,Z2236,Z3752,(R (R Z4999 u14 14) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5199 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1073 u86 86) u93 93) u117 117),Z6814,(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,Z2276,Z3827⟩,⟨⟨(R u7 Z317 7),Z5340,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u92 Z1426 92),Z7083,(R u92 Z1426 92),(R u92 Z1426 92)⟩,Z2735,(R Z4116 u14 14)⟩,⟨⟨Z499,(R (R Z5495 u114 114) u117 117),Z499,Z499⟩,⟨Z1779,Z7469,Z1779,Z1779⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4702⟩,⟨⟨(R u71 Z742 71),(R (R Z5804 u114 114) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2023 71),Z3563,Z4874⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5220 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),(R (R Z6861 u52 52) u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u63 Z2420 63),Z3868⟩,⟨⟨(R u7 Z335 7),Z5385,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R Z7170 u52 52) u116 116),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4286 u48 48)⟩,⟨⟨Z548,(R Z5617 u45 45),Z548,Z548⟩,⟨Z1822,Z7547,Z1822,Z1822⟩,Z3357,(R Z4769 u86 86)⟩,⟨⟨Z807,(R (R (R Z5847 u48 48) u117 117) u120 120),Z807,Z807⟩,(R u57 (R u42 Z2091 42) 57),Z3613,(R (R (R Z4929 u14 14) u45 45) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5277 u45 45) u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1202,Z6918,Z1202,Z1202⟩,(R (R Z2504 u110 110) u128 128),(R Z3984 u86 86)⟩,⟨⟨(R u1 Z389 1),(R (R Z5412 u117 117) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1606,Z7241,Z1606,Z1606⟩,(R u121 Z2956 121),(R Z4357 u120 120)⟩,⟨⟨(R u92 Z588 92),(R (R Z5639 u114 114) u117 117),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R Z1867 u116 116),Z7701,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3430,(R Z4793 u114 114)⟩,⟨⟨Z859,Z6720,Z859,Z859⟩,Z2189,Z3691,(R (R Z4962 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5301 u86 86) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7005,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2626,Z4043⟩,⟨⟨(R u42 Z444 42),(R Z5450 u117 117),(R u42 Z444 42),(R u42 Z444 42)⟩,⟨(R u65 Z1698 65),Z7308,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z3046 121),(R Z4502 u120 120)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5687 u48 48) u114 114),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u118 (R u102 Z1969 102) 118),(R (R Z7815 u52 52) u116 116),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,Z3498,(R Z4830 u45 45)⟩,⟨⟨(R Z938 u20 20),Z6760,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2240,Z3757,(R (R (R Z5029 u14 14) u45 45) u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17871 ok17871)
