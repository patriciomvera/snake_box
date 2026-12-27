import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s33425 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539307) (lf 7969786166841337839658) (lf 155653)) (node (lf 123705863938193) (lf 1026926274868150296) (lf 123705863938193) (lf 123705863938193)) (node (lf 5973270537) (lf 8634112154473037873206) (lf 5973270537) (lf 5973270537)) (node (lf 61030076604459) (lf 7674638242969750470664) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1269899) (lf 864776899422322716) (lf 8191291226307494019142) (lf 1269899)) (node (lf 1515685) (lf 8855256896282189807644) (lf 1515685) (lf 1515685)) (node (lf 6510223377) (lf 9150593986731289870426) (lf 6510223377) (lf 6510223377)) (node (lf 1657386792661942320) (lf 828753600296828940) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5570224147) (lf 1144013270459334708) (lf 5570224147) (lf 5570224147)) (node (lf 12953460909) (lf 8043645201829859950636) (lf 12953460909) (lf 12953460909)) (node (lf 991321) (lf 134702523662358) (lf 991321) (lf 991321)) (node (lf 140204243271902) (lf 8191246162823429537812) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 85232590831888008332066826) (lf 1117018060974129252) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 434221) (lf 8265096207105371308084) (lf 434221) (lf 434221)) (node (lf 12986944728738332016672) (lf 7674476113383164837896) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3260711) (lf 7305703374689027883040) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3408249) (lf 7305793455477668479024) (lf 1335435)) (node (lf 11476967587) (lf 1053962166686400536) (lf 11476967587) (lf 11476967587)) (node (lf 14698537163) (lf 8634058116775067467840) (lf 14698537163) (lf 14698537163)) (node (lf 16175177963) (lf 7674728314962298044424) (lf 16175177963) (lf 16175177963))) (node (node (lf 6346382602072256233604) (lf 1116978477548142603) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15771984035) (lf 8634031075386093895708) (lf 15771984035) (lf 15771984035)) (node (lf 679955) (lf 9150621011627589025888) (lf 679955) (lf 679955)) (node (lf 2007267) (lf 7674737324360576057356) (lf 2007267) (lf 2007267))) (node (node (lf 46732801155093) (lf 954868683179196480) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170915) (lf 8265123224305089069100) (lf 12148170915) (lf 12148170915)) (node (lf 136354476007636) (lf 134702523793446) (lf 136354476007636) (lf 136354476007636)) (node (lf 3383707) (lf 7305649325995941199894) (lf 3383707) (lf 3383707))) (node (node (lf 2214830101) (lf 1144046255808168048) (lf 2214830101) (lf 2214830101)) (node (lf 4362477601) (lf 8634085131775761973300) (lf 4362477601) (lf 4362477601)) (node (lf 6913024067) (lf 5903633718300100444168) (lf 6913024067) (lf 6913024067)) (node (lf 3277119) (lf 7453376406470775062560) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630814725) (lf 85770966892555) (lf 999906881764573252) (lf 4630814725)) (node (lf 10773348927599370608644) (lf 1117024657037197336) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15906414733) (lf 8855491103254022799424) (lf 15906414733) (lf 15906414733)) (node (lf 69826572574799) (lf 5534689831825006821388) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1433759) (lf 1026915282100977708) (lf 1433759) (lf 1433759)) (node (lf 130303739125901) (lf 8634103132980131954716) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530437) (lf 9372063008604333998182) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147495) (lf 7305631310497920057364) (lf 8121147495) (lf 8121147495))) (node (node (lf 954862087519248530) (lf 1144019866924613643) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1499191) (lf 9150611975841031946284) (lf 1499191) (lf 1499191)) (node (lf 122060489244826) (lf 134703731900490) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260687) (lf 882806692101259286) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 864785690750451736) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 9150666023434607001652) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 6493974564656153624584) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424597) (lf 7674728330355460833316) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122439) (lf 123154362794008) (lf 972891874627551294) (lf 1122439)) (node (lf 10847144912192639614982) (lf 7822230220953321111580) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449862223) (lf 9150593983432754987092) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994799) (lf 6051207673089068548108) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805715085) (lf 981883680853491723) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 8412526040109193527340) (lf 7449468967) (lf 7449468967)) (node (lf 6375923735) (lf 1103496267042521096) (lf 6375923735) (lf 6375923735)) (node (lf 2039929) (lf 882806691967041556) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768341) (lf 1053962168632688730) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526455) (lf 8412535051706494795828) (lf 12953526455) (lf 12953526455)) (node (lf 140202699612367) (lf 1103496271471706186) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244315) (lf 7969885235038023893014) (lf 3244315) (lf 3244315))) (node (node (lf 35736342749209) (lf 1053941275965161496) (lf 35736342749209) (lf 35736342749209)) (node (lf 1026937276495052932) (lf 8634031089679745056822) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847527) (lf 828753600028393480) (lf 16577847527) (lf 16577847527)) (node (lf 3490145) (lf 972878685722574886) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 936849888971980842) (lf 286739)) (node (lf 1008894837821505680) (lf 1116998268757737496) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5973352457) (lf 9371999931821271629878) (lf 5973352457) (lf 5973352457)) (node (lf 1630363545428901930) (lf 882806691161735176) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 80999653353768227677749252) (lf 981870486713761803) (lf 8781650087062056714310) (lf 80999653353768227677749252)) (node (lf 1515657) (lf 8043645193033766928412) (lf 1515657) (lf 1515657)) (node (lf 16174948559) (lf 9150612001129799385178) (lf 16174948559) (lf 16174948559)) (node (lf 16175194321) (lf 828759097855049740) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161191059) (lf 954863182198259719) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607917) (lf 8633941012189639344172) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769429) (lf 1103503964563554326) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204243271902) (lf 7305604289999667413014) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10537361555) (lf 1117019160485757030) (lf 10537361555) (lf 10537361555)) (node (lf 35738356211743) (lf 8855392017465150701620) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025113761) (lf 5903624711100845686792) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 101165807681568) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597603) (lf 3506553) (lf 7453376415266868084784) (lf 1597603)) (node (lf 12013887651) (lf 1053965465221333016) (lf 12013887651) (lf 12013887651)) (node (lf 15772377291) (lf 8412724209487914467392) (lf 15772377291) (lf 15772377291)) (node (lf 16175177957) (lf 7674737322161552801800) (lf 16175177957) (lf 16175177957))) (node (node (lf 647215) (lf 810742499986800684) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 8265123215508996046876) (lf 3288703019) (lf 3288703019)) (node (lf 14295916691) (lf 9372063005305799114848) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 5903633724897170210836) (lf 2023635) (lf 2023635))) (node (node (lf 83418980732527781374738436) (lf 1008911876090232843) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466531) (lf 8855419034664868462636) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 1103500667102363686) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 7231871356900223533078) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397517) (lf 819740897712504856) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953518240) (lf 8486529193584326639668) (lf 12953518240) (lf 12953518240)) (node (lf 15772459235) (lf 828744803935240200) (lf 15772459235) (lf 15772459235)) (node (lf 3293509) (lf 7674755349754201849888) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221568645) (lf 128651921014795) (lf 972886383511928902) (lf 13221568645)) (node (lf 11611185285) (lf 7084324429206577840156) (lf 11611185285) (lf 11611185285)) (node (lf 129755929673868) (lf 9372026958916594040896) (lf 129755929673868) (lf 129755929673868)) (node (lf 69826438324303) (lf 6124985642184786214924) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187857) (lf 1053936880133685292) (lf 1187857) (lf 1187857)) (node (lf 1062946280693907596) (lf 9150620974244193681436) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1098997070630109380) (lf 1103458883646619656) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1040503) (lf 828752501322055700) (lf 1040503) (lf 1040503))) (node (node (lf 1237015) (lf 1008922874092453972) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 9150620983040286703660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338139) (lf 134703730999358) (lf 6510338139) (lf 6510338139)) (node (lf 3195157) (lf 972878684648833046) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 1026915279751708696) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 8043645207327418089526) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 7674566185375712411656) (lf 15369543845) (lf 15369543845)) (node (lf 3424599) (lf 7969885242734605287460) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 126450682494987) (lf 8191246189211708604484) (lf 1122313)) (node (lf 15503646887) (lf 8486313007608072929308) (lf 15503646887) (lf 15503646887)) (node (lf 16040730831) (lf 9150611997831264501844) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452463) (lf 7231799293808627335180) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879456905) (lf 1026919680147488820) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 9150395803058917769260) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856315781142) (lf 1103463281961631756) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 25233924184) (lf 999900282278887444) (lf 25233924184) (lf 25233924184))) (node (node (lf 48930482233367) (lf 1026943869403299936) (lf 48930482233367) (lf 48930482233367)) (node (lf 136902151184565) (lf 9150404814656219037748) (lf 136902151184565) (lf 136902151184565)) (node (lf 1144037465621479582) (lf 1103512765085892696) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3178785) (lf 8781587010278994346006) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293661) (lf 864791188308672536) (lf 53330676293661) (lf 53330676293661)) (node (lf 6912860231) (lf 8412697182392592056374) (lf 6912860231) (lf 6912860231)) (node (lf 9076870067985174806694) (lf 7969741112153366380552) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424613) (lf 7305793449980110340134) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 7674737340853250474026) (lf 1204357)) (node (lf 1008911880453062800) (lf 1026937269984591896) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1663051) (lf 8412670166292385923136) (lf 1663051) (lf 1663051)) (node (lf 130307900137643) (lf 999900281473581064) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 9731940485) (lf 1008892087766876188) (lf 8781623070961850581072) (lf 9731940485)) (node (lf 10994466657705893576714) (lf 8633941003393546321948) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 132506252353681) (lf 9150639022727563657306) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919390896) (lf 936849886958714892) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013756563) (lf 1008906378532012043) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 8043735273822407524396) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426865689) (lf 1103490771094913056) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260675) (lf 7231844335302459260950) (lf 3260675) (lf 3260675))) (node (node (lf 8043492070650799079562) (lf 1144040757645852683) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893667069982) (lf 8412697181293080428596) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709957996704) (lf 828743704423596040) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244337) (lf 972878685319921696) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 8191291214212866113584) (lf 1409359877)) (node (lf 55528357404707) (lf 1035953265466703896) (lf 55528357404707) (lf 55528357404707)) (node (lf 15906513099) (lf 9371954901322555981888) (lf 15906513099) (lf 15906513099)) (node (lf 15906676909) (lf 7674755336560062316552) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 864785690750451723) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 9150566931048665137180) (lf 3288703013) (lf 3288703013)) (node (lf 1744981) (lf 9150639028225121796196) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 828744804740546580) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670547) (lf 1053947873035026439) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557072917) (lf 8486511174787770613804) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224275482) (lf 1103489672657010736) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195149) (lf 6494019608349008805910) (lf 3195149) (lf 3195149))) (node (node (lf 87971467575444) (lf 1026906483658555416) (lf 87971467575444) (lf 87971467575444)) (node (lf 4765294659) (lf 9371972909123995729972) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 7674521149379438624776) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 7305676355290286866468) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 94567060045848) (lf 972891881070067792) (lf 11074183301)) (node (lf 99517413499013) (lf 8412490002516081475612) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436465223) (lf 8486484175180238897236) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090855) (lf 666609714825691148) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5435957261) (lf 1116987273641295883) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 9150666010240467468316) (lf 3288719403) (lf 3288719403)) (node (lf 1098997070629994644) (lf 1103472077786349576) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 974903) (lf 828753600833699860) (lf 974903) (lf 974903))) (node (node (lf 2080579607) (lf 1053958870097805396) (lf 2080579607) (lf 2080579607)) (node (lf 1107986675685277862) (lf 9371999926323713490988) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8523604059) (lf 1103496271069052996) (lf 8523604059) (lf 8523604059)) (node (lf 3162391) (lf 972859988790198294) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 1116987273641295896) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021381) (lf 8633941017687197483062) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808136231) (lf 6272631650169745866760) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 828755801064947750) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9731907717) (lf 136347495104523) (lf 8781587035567761784900) (lf 9731907717)) (node (lf 12416589991) (lf 9371756723147742019612) (lf 12416589991) (lf 12416589991)) (node (lf 14966972615) (lf 9150639019429028773972) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762365821102) (lf 6272586616372495335436) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14027202705) (lf 1053941275965161479) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 8043600165833586163756) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 1103496267310956556) (lf 1777753) (lf 1777753)) (node (lf 2007277) (lf 972858889278570516) (lf 2007277) (lf 2007277))) (node (node (lf 48929945329673) (lf 1080987064931844192) (lf 48929945329673) (lf 48929945329673)) (node (lf 12013887643) (lf 8265006135112823734324) (lf 12013887643) (lf 12013887643)) (node (lf 1843297) (lf 5903588682303826657288) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 7969930273233320935450) (lf 3178789) (lf 3178789))) (node (node (lf 87046200935750735069642768) (lf 1035927976698888216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 126457193447558) (lf 8412724203990356328502) (lf 126457193447558) (lf 126457193447558)) (node (lf 1974503) (lf 7305676339897124077576) (lf 1974503) (lf 1974503)) (node (lf 3408231) (lf 7453376409769309945894) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 891813893100847152) (lf 1204359)) (node (lf 3422855203) (lf 1117009263874179096) (lf 3422855203) (lf 3422855203)) (node (lf 12175328513094792527882) (lf 9150539929242110165056) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 129207851638955) (lf 936823494652968968) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 95118293049477) (lf 1053928083772227612) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234467) (lf 8043735265026314502172) (lf 11611234467) (lf 11611234467)) (node (lf 6107603027) (lf 9372063002007264231514) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 7674728317161321299980) (lf 811059) (lf 811059))) (node (node (lf 29139004465171) (lf 1053942377691824182) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691405331) (lf 8634031084182186917932) (lf 3691405331) (lf 3691405331)) (node (lf 8120901657) (lf 1103490771363348516) (lf 8120901657) (lf 8120901657)) (node (lf 3350935) (lf 6272631657866327261206) (lf 3350935) (lf 3350935))) (node (node (lf 2214830107) (lf 1117021358502264843) (lf 2214830107) (lf 2214830107)) (node (lf 1581121) (lf 9150566944242804670516) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 7674512142180183867400) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 7305793446681575456800) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 118759604551742) (lf 2483134469)) (node (lf 55528894275589) (lf 1144039658134208536) (lf 55528894275589) (lf 55528894275589)) (node (lf 15906463885) (lf 9150611986836148224064) (lf 15906463885) (lf 15906463885)) (node (lf 69826572574827) (lf 8191291192222633558024) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695883) (lf 954857684640038923) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 8634085118581622439964) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522515988) (lf 9372063007504822370404) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007253) (lf 7969669061156398088212) (lf 2007253) (lf 2007253))) (node (node (lf 117110136348821) (lf 1116998268757737479) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098979476296319140) (lf 9371954890327439704108) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245066907) (lf 1103500667773452336) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 7305703369191469744150) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 1116978477548142616) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 9371981916323250487348) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 7674539163777948139528) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 936849888569327652) (lf 3178833) (lf 3178833)))) (node (node (node (lf 73735) (lf 100064618266648) (lf 891820483057057854) (lf 73735)) (node (lf 1368103) (lf 9150359765465805717532) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 9371927890719907987540) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735759) (lf 7674512144379207122956) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3288604689) (lf 864790093830291508) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 7084360466799689891884) (lf 3154468903) (lf 3154468903)) (node (lf 6376022087) (lf 134699301715976) (lf 6376022087) (lf 6376022087)) (node (lf 17114783975) (lf 828759098391920660) (lf 17114783975) (lf 17114783975))) (node (node (lf 86871553228934) (lf 1008926172358901850) (lf 86871553228934) (lf 86871553228934)) (node (lf 1107986125593821334) (lf 7084369478396991160372) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 140202833862875) (lf 1103492972668338246) (lf 140202833862875) (lf 140202833862875)) (node (lf 3424537) (lf 8191237156723686408214) (lf 3424537) (lf 3424537))) (node (node (lf 14966579351) (lf 981883680853491736) (lf 14966579351) (lf 14966579351)) (node (lf 15369674949) (lf 8043735279319965663286) (lf 15369674949) (lf 15369674949)) (node (lf 13208400238163494748198) (lf 7674584199774221926408) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3318163) (lf 882806693175001126) (lf 3318163) (lf 3318163)))) (node (node (node (lf 221195) (lf 810733698323546119) (lf 7969903275824812474438) (lf 221195)) (node (lf 1368201) (lf 8264961085922410414108) (lf 1368201) (lf 1368201)) (node (lf 6510223439) (lf 9372062998708729348180) (lf 6510223439) (lf 6510223439)) (node (lf 62129856716849) (lf 7969714092754625363980) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422724115) (lf 1080962874132037643) (lf 3422724115) (lf 3422724115)) (node (lf 11216124835161333678096) (lf 8855256905078282829868) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5973385241) (lf 1103489670777962516) (lf 5973385241) (lf 5973385241)) (node (lf 1720444884563640414) (lf 8191237155624174780436) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10330573015638421454856) (lf 1035953265466703883) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11946770586) (lf 8855301945472603127860) (lf 11946770586) (lf 11946770586)) (node (lf 53332287299617) (lf 6493884492663606050824) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309861) (lf 828753601639006240) (lf 3309861) (lf 3309861))) (node (node (lf 106113677910173) (lf 1144014369366392856) (lf 106113677910173) (lf 106113677910173)) (node (lf 5973270597) (lf 8634103147273783115830) (lf 5973270597) (lf 5973270597)) (node (lf 2040049) (lf 828759097586614280) (lf 2040049) (lf 2040049)) (node (lf 3391851) (lf 8191291208715307974694) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 8191147095726255112234) (lf 286725)) (node (lf 123708011454621) (lf 1035933474257109016) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973352517) (lf 9150620988537844842550) (lf 5973352517) (lf 5973352517)) (node (lf 58830516477995) (lf 7969786148149640167432) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1400971) (lf 864776894657298443) (lf 8781587036667273412678) (lf 1400971)) (node (lf 1351817) (lf 9150404801462079504412) (lf 1351817) (lf 1351817)) (node (lf 62128917192721) (lf 9371954915616207143002) (lf 62128917192721) (lf 62128917192721)) (node (lf 202317723467824) (lf 7305658327697637818380) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10134659219) (lf 1144013269854748683) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 8265006130714777223212) (lf 11879686289) (lf 11879686289)) (node (lf 729113) (lf 1103489670912180246) (lf 729113) (lf 729113)) (node (lf 17114775790) (lf 7969930269934786052116) (lf 17114775790) (lf 17114775790))) (node (node (lf 10404368998033136959498) (lf 1144039658134208523) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 434205) (lf 8412670159695316156468) (lf 434205) (lf 434205)) (node (lf 1585320401054597152) (lf 7969624018563054534664) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309863) (lf 7674638256163890004000) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3424633) (lf 7674728336952530599984) (lf 1597579)) (node (lf 12013838499) (lf 1117012562409111576) (lf 12013838499) (lf 12013838499)) (node (lf 15772278987) (lf 8855419045659984740416) (lf 15772278987) (lf 15772278987)) (node (lf 15906726117) (lf 7969876220142187741192) (lf 15906726117) (lf 15906726117))) (node (node (lf 647179) (lf 1144000075715018759) (lf 647179) (lf 647179)) (node (lf 8633859947400709554314) (lf 8855392004271011168284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107586627) (lf 9150639026026098540640) (lf 6107586627) (lf 6107586627)) (node (lf 2007251) (lf 7969885229540465754124) (lf 2007251) (lf 2007251))) (node (node (lf 46732801187861) (lf 954868679756480523) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 8412697176895033917484) (lf 12148170899) (lf 12148170899)) (node (lf 16644776148) (lf 1103489671985922086) (lf 16644776148) (lf 16644776148)) (node (lf 3178761) (lf 7674584207470803320854) (lf 3178761) (lf 3178761))) (node (node (lf 1946329101) (lf 1144050653250650123) (lf 1946329101) (lf 1946329101)) (node (lf 106115288670369) (lf 8855446060660679245876) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181459523) (lf 6051207670890045292552) (lf 7181459523) (lf 7181459523)) (node (lf 3309887) (lf 7674737335355692335136) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9463472261) (lf 100064618266635) (lf 1071964475802632260) (lf 9463472261)) (node (lf 11611185315) (lf 1144050653250650136) (lf 11611185315) (lf 11611185315)) (node (lf 129756332376260) (lf 9150639008433912496192) (lf 129756332376260) (lf 129756332376260)) (node (lf 69826572574767) (lf 5682263784414951669772) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1695903) (lf 1026915279751708683) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 8855464061865049227292) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530389) (lf 9150666053121420951658) (lf 119311307530389) (lf 119311307530389)) (node (lf 991351) (lf 7674566191972782178324) (lf 991351) (lf 991351))) (node (node (lf 954862087049461892) (lf 1008922871206674439) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307680295) (lf 9371972904725949218860) (lf 34638307680295) (lf 34638307680295)) (node (lf 122060489179290) (lf 134704134553680) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293455) (lf 891813891356016662) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 954857684640038936) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 9372026952319524274228) (lf 15235342531) (lf 15235342531)) (node (lf 195719848296484) (lf 828750301493461000) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490133) (lf 7969876235535350530084) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 123151744958475) (lf 1071971067906097214) (lf 1237127)) (node (lf 10847144912193109417990) (lf 8043591149838238384156) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027448523) (lf 9371954912317672259668) (lf 14027448523) (lf 14027448523)) (node (lf 140203773485263) (lf 6272568601973985820684) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11879456909) (lf 1008905281637974068) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 8486313016404165951532) (lf 7449600047) (lf 7449600047)) (node (lf 7986733079) (lf 1103500665089097736) (lf 7986733079) (lf 7986733079)) (node (lf 206716307161176) (lf 891813891221798932) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 13745439023113) (lf 1117012563415990362) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184567) (lf 8486322028001467220020) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202699612319) (lf 1103500669518282826) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277083) (lf 8191246163922941165590) (lf 3277083) (lf 3277083))) (node (node (lf 53328528793625) (lf 1080962874132037656) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630279) (lf 8855392018564662329398) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 7231871349203642138632) (lf 16040911047) (lf 16040911047)) (node (lf 3514795) (lf 999900283486847014) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 972878685991010346) (lf 77978150488493595035746308)) (node (lf 1008911880453079196) (lf 1144019866924613656) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1477229061658427460) (lf 9150666024534118629430) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1630361895557480490) (lf 891813890416492552) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 9887580933094851559428) (lf 1008892084880637959) (lf 7969930299621600002122) (lf 9887580933094851559428)) (node (lf 828759099600830600) (lf 8265006121918684200988) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16175079633) (lf 9371972930014716657754) (lf 16175079633) (lf 16175079633)) (node (lf 16175177937) (lf 7305703363693911605260) (lf 16175177937) (lf 16175177937))) (node (node (lf 10403111059) (lf 954863182198259723) (lf 10403111059) (lf 10403111059)) (node (lf 12953460881) (lf 8855301941074556616748) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332377) (lf 1103490770692259866) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162371) (lf 7969687076654419230742) (lf 3162371) (lf 3162371))) (node (node (lf 14698127515) (lf 1117019159478976523) (lf 14698127515) (lf 14698127515)) (node (lf 69823350956087) (lf 9150539922645040398388) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709622460577) (lf 6051198663690790535176) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309867) (lf 882806692772347936) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7674737344151785357360) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 1080987063388209176) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 8634085138372831739968) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974509) (lf 7969885227341442498568) (lf 1974509) (lf 1974509))) (node (node (lf 81605370723245044590002182) (lf 810742494416699403) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 8412697168098940895260) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 8634112179761805312100) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 6051207677487115059220) (lf 2023603) (lf 2023603))) (node (node (lf 83418980840614172431630340) (lf 1026926274868150283) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466515) (lf 9150566939844758159404) (lf 1466515) (lf 1466515)) (node (lf 52232909905995) (lf 1103503965637296166) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293449) (lf 7305658333195195957270) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 864776894657298456) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953452704) (lf 8634103146174271488052) (lf 12953452704) (lf 12953452704)) (node (lf 15369789635) (lf 7231799291609604079624) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 7969930276531855818784) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000375941) (lf 131950455947275) (lf 999907981276201030) (lf 10000375941)) (node (lf 15369347237) (lf 7822194192156302082076) (lf 15369347237) (lf 15369347237)) (node (lf 129756332327052) (lf 9372062987713613070400) (lf 129756332327052) (lf 129756332327052)) (node (lf 110620845065368920025317422) (lf 6272559594774731063308) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140957193) (lf 1080958477629521964) (lf 1140957193) (lf 1140957193)) (node (lf 1062944631225090188) (lf 8855491083462813499420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098997070630109332) (lf 1103463281693196296) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523800631) (lf 7305649324896429572116) (lf 8523800631) (lf 8523800631))) (node (node (lf 30238247673875) (lf 1026937269984591883) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512780695877238806) (lf 9371981911925203976236) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 134704133701694) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 999900282413105174) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 1035922479140667416) (lf 6375596055) (lf 6375596055)) (node (lf 6778560579) (lf 8265006136212335362102) (lf 6778560579) (lf 6778560579)) (node (lf 9003074083391570215076) (lf 7969714090555602108424) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490135) (lf 8191246171619522560036) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1677795333) (lf 128651921014808) (lf 7969903274725300846660) (lf 1677795333)) (node (lf 8486322024707295297670) (lf 8633886960198017777692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 9371972926716181774420) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762366017742) (lf 7305586270103599759372) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14026940553) (lf 1026919677798285323) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 9371756731943835041836) (lf 11745452199) (lf 11745452199)) (node (lf 12618104419557378146326) (lf 1103478675124649996) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16712130777) (lf 1071957876316946452) (lf 16712130777) (lf 16712130777))) (node (node (lf 48929945346057) (lf 1035951068658057312) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711622837) (lf 9371765743541136310324) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161129118) (lf 1103512765488545886) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211553) (lf 8191327228716233981974) (lf 3211553) (lf 3211553))) (node (node (lf 53328528744465) (lf 954863182198259736) (lf 53328528744465) (lf 53328528744465)) (node (lf 843847) (lf 8634058111277509328950) (lf 843847) (lf 843847)) (node (lf 16175128805) (lf 8191102041038283653128) (lf 16175128805) (lf 16175128805)) (node (lf 3457381) (lf 7674728331454972461094) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 7969885246033140170794) (lf 1335429)) (node (lf 1335331) (lf 1035944469373550616) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 8486457142587358347328) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962059) (lf 1071957875511640072) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95118293082253) (lf 1026906486007955484) (lf 8781650092559614853200) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 8855301932278463594524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069898670224) (lf 9371999951612480929882) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974947) (lf 972878683977744396) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 1035927978913873974) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 8265096202707324796972) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 1103496268653133856) (lf 8120967257) (lf 8120967257)) (node (lf 3293443) (lf 7305631311597431685142) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 1080992562489983082) (lf 1286173) (lf 1286173)) (node (lf 11732696719620923834398) (lf 8486484157588052852788) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123709555343520) (lf 7231790284410349322248) (lf 123709555343520) (lf 123709555343520)) (node (lf 3309873) (lf 999900283084193824) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 8781623053369664536624) (lf 2483101701)) (node (lf 55528894275619) (lf 1053967664244621336) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027415693) (lf 8486529200181396406336) (lf 14027415693) (lf 14027415693)) (node (lf 1941677) (lf 7969903241739952013320) (lf 1941677) (lf 1941677))) (node (node (lf 1433745) (lf 864785695783780396) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 9371927859933582409756) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 9371999957110039068772) (lf 46734814781461) (lf 46734814781461)) (node (lf 1108019663920054450) (lf 7231799298206673846292) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117110136283283) (lf 1053947873035026443) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387137825643986964) (lf 8634085127377715462188) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224209946) (lf 1103490772168654896) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244301) (lf 828755799991205910) (lf 3244301) (lf 3244301))) (node (node (lf 87971467575436) (lf 1035913683047514136) (lf 87971467575436) (lf 87971467575436)) (node (lf 5033730115) (lf 8634112153373526245428) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 7969669054559328321544) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 7969759141945038684196) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 94567328481304) (lf 1071971072872398928) (lf 13221666949)) (node (lf 125906229502117) (lf 8486276978811053899804) (lf 125906229502117) (lf 125906229502117)) (node (lf 6376005711) (lf 8634058127770183745620) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735787) (lf 7231790286609372577804) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2214731785) (lf 864790088797028359) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 9372026939125384740892) (lf 3288719399) (lf 3288719399)) (node (lf 6376071239) (lf 1103473177297993736) (lf 6376071239) (lf 6376071239)) (node (lf 17114800375) (lf 7305658332095684329492) (lf 17114800375) (lf 17114800375))) (node (node (lf 3691192343) (lf 1053958868151468043) (lf 3691192343) (lf 3691192343)) (node (lf 1107986675685277846) (lf 9150666019036560490540) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 69825364451407) (lf 1103500669115629636) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227927) (lf 7305793441184017317910) (lf 3227927) (lf 3227927))) (node (node (lf 14966595743) (lf 1144008871808172056) (lf 14966595743) (lf 14966595743)) (node (lf 11953940565910645915652) (lf 8855301946572114755638) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 65427854647335) (lf 6493992579054663139336) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473755) (lf 828759099599880230) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79174032212100) (lf 136348770959384) (lf 8191327254005001420868) (lf 79174032212100)) (node (lf 1450151) (lf 7084369465202851627036) (lf 1450151) (lf 1450151)) (node (lf 16040714439) (lf 9371999948313946046548) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762097385646) (lf 8781343810401557757964) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1204243) (lf 1053941277911760948) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 8264961094718503436332) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288981) (lf 1103500665357533196) (lf 6510288981) (lf 6510288981)) (node (lf 1999084) (lf 7305793440084505690132) (lf 1999084) (lf 1999084))) (node (node (lf 48930482233353) (lf 1117015861950873696) (lf 48930482233353) (lf 48930482233353)) (node (lf 1458346) (lf 8412580087702768582708) (lf 1458346) (lf 1458346)) (node (lf 53332690018385) (lf 6051162634893771505672) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195173) (lf 738678303980027936) (lf 3195173) (lf 3195173))) (node (node (lf 87046201075363972919820304) (lf 1053942375476805656) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 126457663250566) (lf 8634085132875273601078) (lf 126457663250566) (lf 126457663250566)) (node (lf 2040039) (lf 7674611221371986198536) (lf 2040039) (lf 2040039)) (node (lf 3424615) (lf 7674737338654227218470) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 936849889374634032) (lf 1335431)) (node (lf 2886000675) (lf 1144030862041055256) (lf 2886000675) (lf 2886000675)) (node (lf 12175328519691862294538) (lf 9371900858127027437632) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1071986469458690250) (lf 972852292208803848) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10537246853) (lf 1080949679992307719) (lf 10537246853) (lf 10537246853)) (node (lf 15772000427) (lf 8265096193911231774748) (lf 15772000427) (lf 15772000427)) (node (lf 5704933395) (lf 8855464099248444571744) (lf 5704933395) (lf 5704933395)) (node (lf 679987) (lf 7969876222341210996748) (lf 679987) (lf 679987))) (node (node (lf 29139004497941) (lf 1080963975187660854) (lf 29139004497941) (lf 29139004497941)) (node (lf 11289650596080848748562) (lf 8855392013067104190508) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 136904298930389) (lf 1103496268921569316) (lf 136904298930389) (lf 136904298930389)) (node (lf 3482023) (lf 6493992586751244533782) (lf 3482023) (lf 3482023))) (node (node (lf 15944730714125) (lf 1144042957273284714) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592305) (lf 9371927873127721943092) (lf 4362592305) (lf 4362592305)) (node (lf 6778806339) (lf 7969660047360073564168) (lf 6778806339) (lf 6778806339)) (node (lf 3522871) (lf 7674728328156437577760) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 891820490707484740) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 1144040757645852696) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15906513093) (lf 9371972915721065496640) (lf 15906513093) (lf 15906513093)) (node (lf 62129856929871) (lf 8781587002582412951560) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302663) (lf 981879282806915083) (lf 1302663) (lf 1302663)) (node (lf 130304007577771) (lf 8855446047466539712540) (lf 130304007577771) (lf 130304007577771)) (node (lf 12544182333624451366932) (lf 9150639029324633423974) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007221) (lf 7305604288900155785236) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283269) (lf 1116998269764829248) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098979476296319124) (lf 8486529189186280128556) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610245001371) (lf 1103512762401538096) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 7674638250666331865110) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 1144000075715018776) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 8855491096656953032756) (lf 14161584323) (lf 14161584323)) (node (lf 195719848542276) (lf 7969687068957837836296) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342673) (lf 972878685588357156) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 105562176487448) (lf 936856480001851454) (lf 188423)) (node (lf 30239724199971) (lf 9371720694350722990108) (lf 30239724199971) (lf 30239724199971)) (node (lf 7449731147) (lf 8412724220483030745172) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735727) (lf 7969660049559096819724) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5436088337) (lf 954862086109429812) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 7822230229749414133804) (lf 4228243499) (lf 4228243499)) (node (lf 6376022039) (lf 1103489669972656136) (lf 6376022039) (lf 6376022039)) (node (lf 17114783927) (lf 7305703368091958116372) (lf 17114783927) (lf 17114783927))) (node (node (lf 100065692762246) (lf 1008926169741606923) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115288719541) (lf 7822239241346715402292) (lf 106115288719541) (lf 106115288719541)) (node (lf 123710025195679) (lf 1103496271203270726) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490073) (lf 8781532967083465801750) (lf 3490073) (lf 3490073))) (node (node (lf 1318945) (lf 1008905279020367896) (lf 1318945) (lf 1318945)) (node (lf 14295801989) (lf 8265096208204882935862) (lf 14295801989) (lf 14295801989)) (node (lf 13208400242012120989734) (lf 7969732104954111623176) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375457) (lf 891813892429758502) (lf 3375457) (lf 3375457)))) (node (node (node (lf 352267) (lf 810733703893778460) (lf 8191264204709729747014) (lf 352267)) (node (lf 12416589989) (lf 8412535038512355262492) (lf 12416589989) (lf 12416589989)) (node (lf 7583965263) (lf 8412724223781565628506) (lf 7583965263) (lf 7583965263)) (node (lf 202317723713616) (lf 8191075021639542636556) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5570207763) (lf 1116991671687872519) (lf 5570207763) (lf 5570207763)) (node (lf 106114751783085) (lf 9150404810258172526636) (lf 106114751783085) (lf 106114751783085)) (node (lf 794713) (lf 1103490770289606676) (lf 794713) (lf 794713)) (node (lf 1720444884563640382) (lf 7453376399873705295892) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10330573015638421438472) (lf 1053967664244621323) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 532533) (lf 9150449850652492824628) (lf 532533) (lf 532533)) (node (lf 1585320401457315920) (lf 7231754255613330292744) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162407) (lf 7305658338692754096160) (lf 3162407) (lf 3162407))) (node (node (lf 123705863954589) (lf 954868679756480536) (lf 123705863954589) (lf 123705863954589)) (node (lf 4765294601) (lf 8855464076158700388406) (lf 4765294601) (lf 4765294601)) (node (lf 136355549855972) (lf 7231916385199915925512) (lf 136355549855972) (lf 136355549855972)) (node (lf 3441003) (lf 8781587019075087368230) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 882806693443436586) (lf 548869)) (node (lf 123708011454609) (lf 1053947873035026456) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436383241) (lf 8855491097756464660534) (lf 5436383241) (lf 5436383241)) (node (lf 1630363545429098570) (lf 8191147077034557440008) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1663115) (lf 954848891969896476) (lf 8191327255104513048646) (lf 1663115)) (node (lf 1515697) (lf 9371765730346996776988) (lf 1515697) (lf 1515697)) (node (lf 12396716473473078771728) (lf 8634103167064992415834) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194349) (lf 828755799320117260) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403094675) (lf 864791193073483830) (lf 10403094675) (lf 10403094675)) (node (lf 16174686381) (lf 8412580083304722071596) (lf 16174686381) (lf 16174686381)) (node (lf 8120901657) (lf 1103490770423824406) (lf 8120901657) (lf 8120901657)) (node (lf 17114775774) (lf 8191291198819703324692) (lf 17114775774) (lf 17114775774))) (node (node (lf 10671595675) (lf 1053968763756265483) (lf 10671595675) (lf 10671595675)) (node (lf 368669) (lf 8486457135990288580660) (lf 368669) (lf 368669)) (node (lf 123710025179345) (lf 8190984947447971807240) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326247) (lf 7969786161343779700768) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3449251) (lf 7969876242132420296752) (lf 1335443)) (node (lf 15235063971) (lf 1144034160575987736) (lf 15235063971) (lf 15235063971)) (node (lf 14698504387) (lf 9150566950839874437184) (lf 14698504387) (lf 14698504387)) (node (lf 1941739) (lf 8191237149027105013768) (lf 1941739) (lf 1941739))) (node (node (lf 385055) (lf 1144000076319801372) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 9150539909450900865052) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 9371999954911015813216) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 8191246158425383026700) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122309) (lf 981890277923356679) (lf 46732801122309) (lf 46732801122309)) (node (lf 1499315) (lf 8486484153190006341676) (lf 1499315) (lf 1499315)) (node (lf 16644833497) (lf 1103490771497566246) (lf 16644833497) (lf 16644833497)) (node (lf 3211529) (lf 7969732112650693017622) (lf 3211529) (lf 3211529))) (node (node (lf 10477894764999764770828) (lf 774704900767711256) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115221553312) (lf 9150593965840568942644) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181459491) (lf 6124994647185017716744) (lf 7181459491) (lf 7181459491)) (node (lf 3350935) (lf 7969885240535582031904) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 123154362793995) (lf 909835988728627270) (lf 10000343173)) (node (lf 12148056227) (lf 6641602571436743295004) (lf 12148056227) (lf 12148056227)) (node (lf 114362766885004) (lf 9371999937318829768768) (lf 114362766885004) (lf 114362766885004)) (node (lf 69826438324327) (lf 5903624713299868942348) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695919) (lf 1035922479140667403) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 9371972895929856196636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 117112149942421) (lf 9372063010803357253738) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 7969714097152671875092) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822230220957683957892) (lf 1008922873824018516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 30239992635415) (lf 8634112148975479734316) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410617757850) (lf 134704671424600) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326223) (lf 909828289865531414) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 981879282806915096) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 9372062981116543303732) (lf 14161633475) (lf 14161633475)) (node (lf 15369789637) (lf 7231844327605877866504) (lf 15369789637) (lf 15369789637)) (node (lf 3359063) (lf 8191237164420267802660) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1368199) (lf 125353386082328) (lf 7674737355146901635140) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 8264952078723155656732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448519) (lf 8634103163766457532500) (lf 14027448519) (lf 14027448519)) (node (lf 140203773485231) (lf 6493929530858903093260) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026940557) (lf 1008905281906409524) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 8633886968994110799916) (lf 11879702699) (lf 11879702699)) (node (lf 7986536471) (lf 1103503963624030216) (lf 7986536471) (lf 7986536471)) (node (lf 25233924214) (lf 936849887495585812) (lf 25233924214) (lf 25233924214))) (node (node (lf 48929945346069) (lf 1117012562409111563) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622839) (lf 8633895980591412068404) (lf 16711622839) (lf 16711622839)) (node (lf 1144037465621479630) (lf 1103500669920936016) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326235) (lf 7969930271034297679894) (lf 3326235) (lf 3326235))) (node (node (lf 35736342732825) (lf 1116991671687872536) (lf 35736342732825) (lf 35736342732825)) (node (lf 581699) (lf 9150539923744552026166) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 7305658325498614562824) (lf 16577781959) (lf 16577781959)) (node (lf 3375461) (lf 1071957877524906022) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 7305793452179133595690) (lf 1106053)) (node (lf 8265006124671624773776) (lf 981901273039798296) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1477229060987322376) (lf 8043735284817523802176) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 13355938164155175485482) (lf 936849886690279432) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 9887652990688889487364) (lf 1008892087498440732) (lf 8191291228506517274698) (lf 9887652990688889487364)) (node (lf 1400875) (lf 8412580074508629049372) (lf 1400875) (lf 1400875)) (node (lf 15101206673) (lf 9150621008329054142554) (lf 15101206673) (lf 15101206673)) (node (lf 132507057660081) (lf 7969786150348663422988) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013723795) (lf 981884783385329718) (lf 12013723795) (lf 12013723795)) (node (lf 16174817457) (lf 9150449846254446313516) (lf 16174817457) (lf 16174817457)) (node (lf 8120901717) (lf 1103492969715548186) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 6051252714582900473878) (lf 3195139) (lf 3195139))) (node (node (lf 14698143899) (lf 1117019160754192486) (lf 14698143899) (lf 14698143899)) (node (lf 69823216672815) (lf 9371900851529957670964) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709958062288) (lf 6124985639985762959368) (lf 123709958062288) (lf 123709958062288)) (node (lf 3178801) (lf 891813892027105312) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3187075) (lf 7969885249331675054128) (lf 1089541)) (node (lf 8338730055520019054755) (lf 1117015860944044056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058124478159274122) (lf 8855446067257749012544) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177901) (lf 8191246156226359771144) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187979) (lf 810742500255236140) (lf 1187979) (lf 1187979)) (node (lf 3020251173) (lf 8634058096983858167836) (lf 3020251173) (lf 3020251173)) (node (lf 14698569875) (lf 9150621013826612281444) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 6124994653782087483412) (lf 1859795) (lf 1859795))) (node (node (lf 83418980840616371454885892) (lf 1026926277485690944) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 9371927868729675431980) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 1103500667370799146) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 7674593214670058078230) (lf 3326217) (lf 3326217))) (node (node (lf 88521223348365) (lf 954848888546885656) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115221553312) (lf 8855464075059188760628) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369789603) (lf 7305586267904576503816) (lf 15369789603) (lf 15369789603)) (node (lf 3490121) (lf 828753601907441700) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074117765) (lf 136348502523915) (lf 1071965575314260038) (lf 11074117765)) (node (lf 12148056197) (lf 8043555121041219354652) (lf 12148056197) (lf 12148056197)) (node (lf 1695823) (lf 8265123246295321624660) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332299202606) (lf 6493920523659648335884) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2214731789) (lf 1080958476085461003) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693858444) (lf 9150638988642703196188) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9002984002601856041108) (lf 1103464381204840456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974951) (lf 7674584206371291693076) (lf 974951) (lf 974951))) (node (node (lf 1677910035) (lf 1035944469373550603) (lf 1677910035) (lf 1677910035)) (node (lf 101717107957911) (lf 8855491092258906521644) (lf 101717107957911) (lf 101717107957911)) (node (lf 8523620447) (lf 134704670638142) (lf 8523620447) (lf 8523620447)) (node (lf 3277077) (lf 1071957876451164182) (lf 3277077) (lf 3277077))) (node (node (lf 6375858207) (lf 1053936877918584856) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021443) (lf 8412580088802280210486) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 8191075019440519381000) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 7969930278730879074340) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1677860873) (lf 131950455947288) (lf 7969930296323065118788) (lf 1677860873)) (node (lf 12416508069) (lf 8855247889082935050268) (lf 12416508069) (lf 12416508069)) (node (lf 14966972619) (lf 8634112170965712289876) (lf 14966972619) (lf 14966972619)) (node (lf 9372026984762366017710) (lf 7674521151578461880332) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11879587985) (lf 1035926877187244043) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 7084369473998944649260) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856315682838) (lf 134702523580428) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 16711884985) (lf 891794094777942036) (lf 16711884985) (lf 16711884985))) (node (node (lf 18143619751945) (lf 1035951066443415563) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711688377) (lf 7822284277342989189172) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621381278) (lf 5460866824533992112136) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244321) (lf 828753601236353050) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293657) (lf 1008906378532012056) (lf 53330676293657) (lf 53330676293657)) (node (lf 113263053914246) (lf 9150566945342316298294) (lf 113263053914246) (lf 113263053914246)) (node (lf 1892581) (lf 6494019600652427411464) (lf 1892581) (lf 1892581)) (node (lf 3506533) (lf 7969876236634862157862) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 101166881423408) (lf 1597573)) (node (lf 2617548835) (lf 1053958868151468056) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 8634031095177303195712) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411962027) (lf 882780298319216648) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10537279629) (lf 1026906483658555403) (lf 10537279629) (lf 10537279629)) (node (lf 11745468587) (lf 9150449837458353291292) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 9150666044325327929434) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 891789696731430924) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 1035927976698888203) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 8412670155297269645356) (lf 3691421747) (lf 3691421747)) (node (lf 6510288921) (lf 1103500666699710496) (lf 6510288921) (lf 6510288921)) (node (lf 3318163) (lf 7674566193072293806102) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 1080992560946429963) (lf 18143888236565) (lf 18143888236565)) (node (lf 96114251527134608588390430) (lf 8634058110177997701172) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859683) (lf 7305577260705321746440) (lf 1859683) (lf 1859683)) (node (lf 3277107) (lf 1071957877122252832) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 108863999754302) (lf 4630585349)) (node (lf 55528894341157) (lf 1080989262411497496) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906463941) (lf 8634103152771341254720) (lf 15906463941) (lf 15906463941)) (node (lf 1957999) (lf 8191264170624869285896) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 954857684640038919) (lf 1695889) (lf 1695889)) (node (lf 3288702989) (lf 8412724189696705167388) (lf 3288702989) (lf 3288702989)) (node (lf 48933972254741) (lf 9150666049822886068324) (lf 48933972254741) (lf 48933972254741)) (node (lf 2040053) (lf 7305586274501646270484) (lf 2040053) (lf 2040053))) (node (node (lf 99516339626117) (lf 1053947875249963072) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740181) (lf 8855446056262632734764) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558295504352788506) (lf 1103492971191943216) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260685) (lf 828759098526138390) (lf 3260685) (lf 3260685))) (node (node (lf 86321998758028) (lf 1053928081825431576) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033746499) (lf 8855473082258443518004) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 8191029983444245594120) (lf 15772442819) (lf 15772442819)) (node (lf 3293515) (lf 7305703376888051138596) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221798021) (lf 98965106622488) (lf 999917876880851032) (lf 13221798021)) (node (lf 125905692565637) (lf 8633850931400998748188) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 8855419056655101018196) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090831) (lf 7305577262904345001996) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288473609) (lf 864790093561856052) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 9372062967922403770396) (lf 4228259887) (lf 4228259887)) (node (lf 6376071191) (lf 1103478674856214536) (lf 6376071191) (lf 6376071191)) (node (lf 16712130791) (lf 7674593213570546450452) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691175955) (lf 1080980467862077524) (lf 3691175955) (lf 3691175955)) (node (lf 9076626847213796245654) (lf 9372026947921477763116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105785658228184424664121374) (lf 1103503967650562116) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277079) (lf 7674728322658879438870) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 864790088797028376) (lf 10671579287) (lf 10671579287)) (node (lf 14295802051) (lf 9150449851752004452406) (lf 14295802051) (lf 14295802051)) (node (lf 13208400242012121219142) (lf 7231862342004387381256) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490139) (lf 7305703377987562766374) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1138699) (lf 139647037456408) (lf 8781623064364780814404) (lf 1138699)) (node (lf 12416508041) (lf 7822239228152575868956) (lf 12416508041) (lf 12416508041)) (node (lf 16040845519) (lf 9150666041026793046100) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 828750301761896460) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1543675923) (lf 1053941275965161483) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 8412535047308448284716) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 729173) (lf 1103478675661520916) (lf 729173) (lf 729173)) (node (lf 2089087) (lf 7674728321559367811092) (lf 2089087) (lf 2089087))) (node (node (lf 10330573015638421454868) (lf 1117015860944044043) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1458330) (lf 8486367063997741006900) (lf 1458330) (lf 1458330)) (node (lf 53332690018337) (lf 6124949611188743929864) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227941) (lf 7674584212968361459744) (lf 3227941) (lf 3227941))) (node (node (lf 87046201075363972919787536) (lf 1080963973643681816) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1035941177349128326) (lf 9371954895824997842998) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974501) (lf 7969759126551875895304) (lf 1974501) (lf 1974501)) (node (lf 3457383) (lf 7969885243834116915238) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 972878686393663536) (lf 1597575)) (node (lf 3422871587) (lf 1008926169741606936) (lf 3422871587) (lf 3422871587)) (node (lf 99740291233317385788735498) (lf 8265123235300205346880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071986469458690218) (lf 7305793433487435923464) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11610988677) (lf 1080949681536499740) (lf 11610988677) (lf 11610988677)) (node (lf 11745452195) (lf 8412670146501176623132) (lf 11745452195) (lf 11745452195)) (node (lf 745555) (lf 9150612004428334268512) (lf 745555) (lf 745555)) (node (lf 1666396739890462770) (lf 8191237151226128269324) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46731190542357) (lf 1116992772206690358) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405043) (lf 9150539918246993887276) (lf 12282405043) (lf 12282405043)) (node (lf 136354476007636) (lf 1103500666968145956) (lf 136354476007636) (lf 136354476007636)) (node (lf 3514795) (lf 828752501456273430) (lf 3514795) (lf 3514795))) (node (node (lf 1946378261) (lf 1117024658043895920) (lf 1946378261) (lf 1946378261)) (node (lf 4362592289) (lf 8412724202890844700724) (lf 4362592289) (lf 4362592289)) (node (lf 6778806307) (lf 8191020976244990836744) (lf 6778806307) (lf 6778806307)) (node (lf 3277117) (lf 7969876233336327274528) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 936856486981271620) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 1117021358502264856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027366541) (lf 8634112159970596012096) (lf 14027366541) (lf 14027366541)) (node (lf 62129856929839) (lf 8191327221019652587528) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1433735) (lf 1008900880973791239) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 9150593952646429409308) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531270608053633044) (lf 9371999958209550696550) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023543) (lf 828750302298767380) (lf 2023543) (lf 2023543))) (node (node (lf 810733704834072708) (lf 1116998268757737483) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098977826827436180) (lf 8634103141776224976940) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 120410684874907) (lf 134703329247300) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 7969786155846221561878) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 810742494416699416) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 9150639001836842729524) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542244) (lf 6051252706886319079432) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375445) (lf 891802890870964260) (lf 3375445) (lf 3375445)))) (node (node (node (lf 319495) (lf 116557292929048) (lf 936857579513495614) (lf 319495)) (node (lf 10846928735012479320070) (lf 6715425576528734748700) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989319) (lf 8634085149367948017748) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485287) (lf 8191020978444014092300) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5436219409) (lf 954862082686615563) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 8043591158634331406380) (lf 7449468971) (lf 7449468971)) (node (lf 5570617367) (lf 1103490769484300296) (lf 5570617367) (lf 5570617367)) (node (lf 16577781943) (lf 7674638249566820237332) (lf 16577781943) (lf 16577781943))) (node (node (lf 100066162565254) (lf 1026940568519524363) (lf 100066162565254) (lf 100066162565254)) (node (lf 12416639157) (lf 8043600170231632674868) (lf 12416639157) (lf 12416639157)) (node (lf 140202833862863) (lf 1103500669249847366) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162395) (lf 7453376400973216923670) (lf 3162395) (lf 3162395))) (node (node (lf 18144022470681) (lf 1026919677798285336) (lf 18144022470681) (lf 18144022470681)) (node (lf 15369543813) (lf 8412670160794827784246) (lf 15369543813) (lf 15369543813)) (node (lf 16040911075) (lf 6272640657369000624136) (lf 16040911075) (lf 16040911075)) (node (lf 3408225) (lf 909828290939273254) (lf 3408225) (lf 3408225)))) (node (node (node (lf 614411) (lf 810733698323546123) (lf 8781560015069509140550) (lf 614411)) (node (lf 1450149) (lf 8486322014807327686684) (lf 1450149) (lf 1450149)) (node (lf 62128917192783) (lf 8634085152666482901082) (lf 62128917192783) (lf 62128917192783)) (node (lf 202317723713584) (lf 7305649320498383061004) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1812127763) (lf 1116991672695062580) (lf 1812127763) (lf 1812127763)) (node (lf 12953460911) (lf 9371765739143089799212) (lf 12953460911) (lf 12953460911)) (node (lf 8120967257) (lf 1103496267847827476) (lf 8120967257) (lf 8120967257)) (node (lf 1720444884563509310) (lf 7674737328758622568468) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1269787) (lf 1080989263955099748) (lf 1269787) (lf 1269787)) (node (lf 532525) (lf 9371810779537410097204) (lf 532525) (lf 532525)) (node (lf 1585320401457315872) (lf 7305541231908302716936) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211559) (lf 7674593220167616217120) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454623) (lf 981890277923356696) (lf 123708011454623) (lf 123708011454623)) (node (lf 5973352519) (lf 9150611981338590085174) (lf 5973352519) (lf 5973352519)) (node (lf 1925227) (lf 7305703361494888349704) (lf 1925227) (lf 1925227)) (node (lf 3457387) (lf 8191327237512327004198) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286731) (lf 3309935) (lf 891813892698193962) (lf 286731)) (node (lf 864779649745649808) (lf 1080969471201902616) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5973254153) (lf 9150639002936354357302) (lf 5973254153) (lf 5973254153)) (node (lf 1630363545429098538) (lf 101164197068808) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1155085) (lf 981870486713761799) (lf 8781623065464292442182) (lf 1155085)) (node (lf 1450121) (lf 7822284264148849655836) (lf 1450121) (lf 1450121)) (node (lf 15101206735) (lf 8855464095949909688410) (lf 15101206735) (lf 15101206735)) (node (lf 132507192107185) (lf 7969759128750899150860) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013707411) (lf 864791188308672523) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 8486367059599694495788) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510288981) (lf 1103500666028621846) (lf 6510288981) (lf 6510288981)) (node (lf 17114710238) (lf 8191327227616722354196) (lf 17114710238) (lf 17114710238))) (node (node (lf 120407194837147) (lf 1080990361923141643) (lf 120407194837147) (lf 120407194837147)) (node (lf 1423172670111186972) (lf 8634031088580233429044) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 123710025179297) (lf 5534689829625983565832) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195179) (lf 8191147090228696973344) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3473785) (lf 8191237171017337569328) (lf 1597587)) (node (lf 11476983971) (lf 1026943867054456856) (lf 11476983971) (lf 11476983971)) (node (lf 15772246211) (lf 9371927879724791709760) (lf 15772246211) (lf 15772246211)) (node (lf 15906726061) (lf 7453376393276635529224) (lf 15906726061) (lf 15906726061))) (node (node (lf 647199) (lf 1144000075715018763) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 9371900838335818137628) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 9372026976508780085344) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 7969930265536739541004) (lf 2023651) (lf 2023651))) (node (node (lf 83417800140907063963435012) (lf 981890277923356683) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 8634058105779951190060) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007636) (lf 1103496269055787046) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227913) (lf 828753600967917590) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397525) (lf 810733698323546136) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953518256) (lf 9371954894725486215220) (lf 12953518256) (lf 12953518256)) (node (lf 15504023779) (lf 6493929528659879837704) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 8191246169420499304480) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 125353386082315) (lf 936857586492899398) (lf 11074084997)) (node (lf 12148121765) (lf 6715389547731715719196) (lf 12148121765) (lf 12148121765)) (node (lf 129756332376204) (lf 9150666030031676768320) (lf 129756332376204) (lf 129756332376204)) (node (lf 61030076833839) (lf 6051198665889813790732) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7600842271574581133446) (lf 1053936877918584843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1062946280693907620) (lf 8634112140179386712092) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307415701) (lf 9372063014101892137072) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800679) (lf 8191075026037589147668) (lf 8523800679) (lf 8523800679))) (node (node (lf 954862087519248516) (lf 1008922871206674443) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34638307581975) (lf 8855473077860397006892) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 134703462531134) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 936849887629803542) (lf 3178773) (lf 3178773))) (node (node (lf 6375596059) (lf 1008900880973791256) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 7822284278442500816950) (lf 15235375299) (lf 15235375299)) (node (lf 15906676933) (lf 7305631303900850290696) (lf 15906676933) (lf 15906676933)) (node (lf 3408215) (lf 7674737337554715590692) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1630343) (lf 126452897726488) (lf 7969885260326791331908) (lf 1630343)) (node (lf 15503515811) (lf 8412526031313100505116) (lf 15503515811) (lf 15503515811)) (node (lf 14966989007) (lf 8855464092651374805076) (lf 14966989007) (lf 14966989007)) (node (lf 140203773452495) (lf 828744804203675660) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805715081) (lf 1026919677798285319) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 8855247897879028072492) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856315781190) (lf 1103512759717183496) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 206716307161176) (lf 972878684514615316) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143619768329) (lf 1144034161180262490) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526453) (lf 8855256909476329340980) (lf 12953526453) (lf 12953526453)) (node (lf 1008928926708908190) (lf 1103503968992739416) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522845) (lf 8191291199919214952470) (lf 3522845) (lf 3522845))) (node (node (lf 53328528777241) (lf 1144013269854748696) (lf 53328528777241) (lf 53328528777241)) (node (lf 647239) (lf 9371900852629469298742) (lf 647239) (lf 647239)) (node (lf 15503777959) (lf 7674593206973476683784) (lf 15503777959) (lf 15503777959)) (node (lf 3391845) (lf 891803990382592038) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 7969876238833885413418) (lf 1138821)) (node (lf 1008911880453079184) (lf 1008922871206674456) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1477229061658411016) (lf 8265096213702441074752) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 131407546245291) (lf 972878683709308936) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 9887652997285959254020) (lf 1008892084880637963) (lf 8191327260602071187536) (lf 9887652997285959254020)) (node (lf 58827026571307) (lf 8486367050803601473564) (lf 58827026571307) (lf 58827026571307)) (node (lf 16174948497) (lf 9371981937213971415130) (lf 16174948497) (lf 16174948497)) (node (lf 16174948529) (lf 891813890684928012) (lf 16174948529) (lf 16174948529))) (node (node (lf 14161207443) (lf 1008906381149601846) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607889) (lf 9371810775139363586092) (lf 132504104607889) (lf 132504104607889)) (node (lf 5973385241) (lf 134702523744288) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 828750302432985110) (lf 3227907) (lf 3227907))) (node (node (lf 14698111123) (lf 1144040758250029158) (lf 14698111123) (lf 14698111123)) (node (lf 69823216672799) (lf 8265123228703135580212) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709958062240) (lf 6493920521460625080328) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211569) (lf 936849888300892192) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3219847) (lf 7969930285327948841008) (lf 872488965)) (node (lf 1351717) (lf 1144037459110920216) (lf 1351717) (lf 1351717)) (node (lf 14027415749) (lf 9150593972437638709312) (lf 14027415749) (lf 14027415749)) (node (lf 1941733) (lf 8781541966586139164680) (lf 1941733) (lf 1941733))) (node (node (lf 1187975) (lf 864785695515344940) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 8855419025868775440412) (lf 24741897609229) (lf 24741897609229)) (node (lf 981901281160872082) (lf 9371981942711529554020) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1859763) (lf 6493929535256949604372) (lf 1859763) (lf 1859763))) (node (node (lf 99516339626131) (lf 1035933474257109003) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187621) (lf 8412724198492798189612) (lf 3557187621) (lf 3557187621)) (node (lf 1558297154224275530) (lf 134702523875376) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178765) (lf 7969741119849947774998) (lf 3178765) (lf 3178765))) (node (node (lf 720662262378037388) (lf 981870486713761816) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 9150611980239078457396) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 7453160220494521352200) (lf 15772475619) (lf 15772475619)) (node (lf 3162443) (lf 7305658340891777351716) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 85770966892568) (lf 936859785516154954) (lf 13221601413)) (node (lf 15369412773) (lf 8264916049926136627228) (lf 15369412773) (lf 15369412773)) (node (lf 5436465227) (lf 8412697198885266473044) (lf 5436465227) (lf 5436465227)) (node (lf 110621361574202983892762670) (lf 828743704692031500) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3288473613) (lf 1116987274648551468) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 9371999917527620468764) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 1103469878763061256) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986798647) (lf 7969732111551181389844) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238650343447) (lf 1053958868151468039) (lf 30238650343447) (lf 30238650343447)) (node (lf 828762948696850582) (lf 9150638997438796218412) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 69825498701903) (lf 1103490773510832196) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293461) (lf 891795194289569814) (lf 3293461) (lf 3293461))) (node (node (lf 10805829787) (lf 1080958476085461016) (lf 10805829787) (lf 10805829787)) (node (lf 6778691653) (lf 8486367065097252634678) (lf 6778691653) (lf 6778691653)) (node (lf 56631493189671) (lf 6125057697579801018376) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391835) (lf 8191291207615796346916) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9739988966106397196292) (lf 136348502523928) (lf 8191291225207982391364) (lf 9739988966106397196292)) (node (lf 1368229) (lf 9150395794262824747036) (lf 1368229) (lf 1368229)) (node (lf 16040714443) (lf 8855491114249139077204) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 7969669056758351577100) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14027071633) (lf 1035926879670681652) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 7822239236948668891180) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422855913029654) (lf 1103490769752735756) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 1121531563521802424) (lf 936830091722735636) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48930482233365) (lf 1053965467167572064) (lf 48930482233365) (lf 48930482233365)) (node (lf 1116998273120780468) (lf 8043645206227906461748) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1144036915530023070) (lf 5534653800828964536328) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277089) (lf 972878684917268506) (lf 3277089) (lf 3277089))) (node (node (lf 87045020344130017658339344) (lf 1026920777309929496) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035941177349128326) (lf 9371927874227233570870) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712081639) (lf 7231889363602151653384) (lf 16712081639) (lf 16712081639)) (node (lf 3359079) (lf 8191237165519779430438) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 882806693846089776) (lf 1138823)) (node (lf 2885984291) (lf 1080980466318344216) (lf 2885984291) (lf 2885984291)) (node (lf 12175256455500754599946) (lf 8855392024062220468288) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411765419) (lf 891787497708175368) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11611021453) (lf 1035913683047514123) (lf 11611021453) (lf 11611021453)) (node (lf 129204361732267) (lf 9371810766343270563868) (lf 129204361732267) (lf 129204361732267)) (node (lf 696403) (lf 9372026973210245202010) (lf 696403) (lf 696403)) (node (lf 811091) (lf 7305793435686459179020) (lf 811091) (lf 811091))) (node (node (lf 29138736029715) (lf 1053942377423388726) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691405347) (lf 8486457131592242069548) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769369) (lf 1103489671851704356) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326211) (lf 7969714098252183502870) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236557) (lf 1117021359509012586) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732696719070564040734) (lf 8855419039062914973748) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6913040483) (lf 7453151213295266594824) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 891800691847708704) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 114361557975102) (lf 1409392645)) (node (lf 55528357404677) (lf 1117018059967332376) (lf 55528357404677) (lf 55528357404677)) (node (lf 13624713357) (lf 8855464081656258527296) (lf 13624713357) (lf 13624713357)) (node (lf 62129856929895) (lf 7969930263337716285448) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302667) (lf 954857688062918700) (lf 1302667) (lf 1302667)) (node (lf 3020201997) (lf 8486511165991677591580) (lf 3020201997) (lf 3020201997)) (node (lf 1531272257522516036) (lf 9372026978707803340900) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007269) (lf 7674521155976508391444) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670533) (lf 1080969471201902603) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973625493) (lf 9150593961442522431532) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765570287405265141786) (lf 1103496269726875696) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293453) (lf 7231916392896497319958) (lf 3293453) (lf 3293453))) (node (node (lf 87971467526284) (lf 1080949679992307736) (lf 87971467526284) (lf 87971467526284)) (node (lf 13356277955) (lf 9150620987438333214772) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 7305604282303086018568) (lf 15772442787) (lf 15772442787)) (node (lf 3342667) (lf 7969786163542802956324) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 98965375057944) (lf 1071978769453793374) (lf 1105927)) (node (lf 8412526040113556504708) (lf 8855211860285916020764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302214727) (lf 9150566961834990714964) (lf 5302214727) (lf 5302214727)) (node (lf 140203907735783) (lf 7453151215494289850380) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5435957257) (lf 864790088797028363) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 6715425585324827770924) (lf 7449485359) (lf 7449485359)) (node (lf 5973270551) (lf 134702523547656) (lf 5973270551) (lf 5973270551)) (node (lf 16712130743) (lf 7969741118750436147220) (lf 16712130743) (lf 16712130743))) (node (node (lf 84022336846697872777953286) (lf 1117009263874179083) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107986675685179542) (lf 9372062976718496792620) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123710025195727) (lf 1103512763743715396) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293463) (lf 7969876227838769135638) (lf 3293463) (lf 3293463))) (node (node (lf 14966579355) (lf 954862082686615576) (lf 14966579355) (lf 14966579355)) (node (lf 15369543875) (lf 9371810780636921724982) (lf 15369543875) (lf 15369543875)) (node (lf 13208400242012121219110) (lf 7305649318299359805448) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3277151) (lf 101166210334758) (lf 3277151) (lf 3277151)))) (node (node (node (lf 106507) (lf 774704900767711243) (lf 7674755370644922777670) (lf 106507)) (node (lf 1515687) (lf 8043600157037493141532) (lf 1515687) (lf 1515687)) (node (lf 1712209) (lf 9372026969911710318676) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 7674566187574735667212) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 1053941278180196404) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 8633895976193365557292) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8120901717) (lf 134702523645972) (lf 8120901717) (lf 8120901717)) (node (lf 69826438225983) (lf 7969876226739257507860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10330573011789929414664) (lf 1144037459110920203) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1392794) (lf 8633941016587685855284) (lf 1392794) (lf 1392794)) (node (lf 53332689952801) (lf 6272523563778688778248) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260709) (lf 7969732118148251156512) (lf 3260709) (lf 3260709))) (node (node (lf 87046201075363972785569808) (lf 1116992771199516696) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 5436399685) (lf 8486529194683838267446) (lf 5436399685) (lf 5436399685)) (node (lf 2040037) (lf 8191120055436793167880) (lf 2040037) (lf 2040037)) (node (lf 3359083) (lf 7969930279830390702118) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 891809487940730928) (lf 1204363)) (node (lf 6644097059) (lf 1026940568519524376) (lf 6644097059) (lf 6644097059)) (node (lf 13893198019) (lf 8412697187890150195264) (lf 13893198019) (lf 13893198019)) (node (lf 1062978719843958954) (lf 7453367386077380771848) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11611119757) (lf 1116978478555529244) (lf 11611119757) (lf 11611119757)) (node (lf 15772016811) (lf 8486457122796149047324) (lf 15772016811) (lf 15772016811)) (node (lf 680003) (lf 9371972933313251541088) (lf 680003) (lf 680003)) (node (lf 2023669) (lf 7453376395475658784780) (lf 2023669) (lf 2023669))) (node (node (lf 29138736029701) (lf 1144014369970962486) (lf 29138736029701) (lf 29138736029701)) (node (lf 1482931) (lf 9371900847131911159852) (lf 1482931) (lf 1482931)) (node (lf 15034163412) (lf 1103478676869480486) (lf 15034163412) (lf 15034163412)) (node (lf 3547567) (lf 7231862349700968775702) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 1117024657037197323) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 8486511179185817124916) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 5682272789415183171592) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 8191237162221244547104) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630683653) (lf 9059893259) (lf 972885284000301124) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 1144042956669141016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906513037) (lf 9150620994035402981440) (lf 15906513037) (lf 15906513037)) (node (lf 69826572574823) (lf 8781623031379431981064) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695879) (lf 1008900880973791243) (lf 1695879) (lf 1695879)) (node (lf 130303739125925) (lf 9371954881531346681884) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531272257522401300) (lf 9150666050922397696102) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523817079) (lf 7231844334202947633172) (lf 8523817079) (lf 8523817079))) (node (node (lf 954848892909928580) (lf 1144019867529101376) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1098979476296204436) (lf 8855464070661142249516) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122060489244874) (lf 134703463465030) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244303) (lf 101165136592918) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 819749693805658136) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 9371999930721760002100) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 6125039683181291503624) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391829) (lf 7305793448880598712356) (lf 3391829) (lf 3391829)))) (node (node (node (lf 581639) (lf 119855827861528) (lf 972886377069330494) (lf 581639)) (node (lf 10847144907794593103878) (lf 7084360458003596869660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731143) (lf 8855446078252865290324) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994831) (lf 8781316788803793485836) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 9731940489) (lf 981883680853491719) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 8264952087519248678956) (lf 4228243495) (lf 4228243495)) (node (lf 7986733127) (lf 1103492968507588616) (lf 7986733127) (lf 7986733127)) (node (lf 1144050661371723958) (lf 7969786154746709934100) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 819742003734659206) (lf 1035947767908483083) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136901614297269) (lf 8264961099116549947444) (lf 136901614297269) (lf 136901614297269)) (node (lf 140202833862815) (lf 1103503967784779846) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195163) (lf 7674737329858134196246) (lf 3195163) (lf 3195163))) (node (node (lf 35736342749213) (lf 1035926877187244056) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377182341) (lf 8486457137089800208438) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007367) (lf 6494001586253917896712) (lf 15504007367) (lf 15504007367)) (node (lf 3440993) (lf 936849888703545382) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1155211) (lf 819740903148535836) (lf 7969930297422576746566) (lf 1155211)) (node (lf 12416491657) (lf 8633895967397272535068) (lf 12416491657) (lf 12416491657)) (node (lf 7584096337) (lf 8855446081551400173658) (lf 7584096337) (lf 7584096337)) (node (lf 1657386792661942320) (lf 7969732107153134878732) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3422740499) (lf 1116991671687872523) (lf 3422740499) (lf 3422740499)) (node (lf 132504104607919) (lf 7822284272944942678060) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510288921) (lf 1103500665894404116) (lf 6510288921) (lf 6510288921)) (node (lf 140204310388959) (lf 7969885233938512265236) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10404098780955983101962) (lf 1080989262411497483) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 532509) (lf 8043735278220454035508) (lf 532509) (lf 532509)) (node (lf 1585320401457250336) (lf 7453115184498247565320) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227943) (lf 8191102054232423186464) (lf 3227943) (lf 3227943))) (node (node (lf 106113677893777) (lf 1008911876090232856) (lf 106113677893777) (lf 106113677893777)) (node (lf 5436399625) (lf 9371972910223507357750) (lf 5436399625) (lf 5436399625)) (node (lf 61030076801099) (lf 7453277314084833198088) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506539) (lf 7305703380186586021930) (lf 3506539) (lf 3506539)))))))
set_option maxRecDepth 524288 in
private def p33425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42f2864c0ef21910cf635d833c8547020c15144cb8d72132a0afc06302bd028603f80a082b3018c0ac45cb8d6e172a268c6b909a1133635c84cc89931ae426444cf8d72133a19dc6bb06750cfe35d833e86731aec19c46ef8d6a1bba853c081214d0646040819087e3019c1f843f380ce0fca870c6bb21c1437e1df90dea3cf0124867426b80ca09aa0f7c76d03dd479631786f2a34f469c03751e380f203dc0ca817ea3c316d401551df8206056e031815aa2f703548bd51dd887e1bca86ac1d102bb018c0ae483181c201fc85880a08f1f18cc16347878f1e1e1a039c58921a9010e021806100e50e5e4188396a3b71a248ecc58b0925475e0e98587041147562c3820a87eb019c1fa51d3856608ea8e8c0ef0925473e3768524a39b161c0e9856ca397189c16447a38ca61c1a3cfc7d90f451dfe3bf881d0f3d472635487048f6f1e943db51c78e5e1d76416875ca38b03d40b08156a387009c00883e0a17f012485f47418566033c8a0425f80ba097a055c7410155470623380c6a37f45c404642fd85fa031a3a6c8050e991fc62ea88170fe110761da841c8f271e4c055514385b2450a3d8c82f0f6146f604182e5018d10b6042842ca377019417380c6a37308ec1bd82f4a36f119c2b74001868e00028dac02f011946ce39387888e8b1d1405551ab8dee0e5a20ec60108391cee39d80aaa33b0c341d55145a28a097a418d1ab0155205e41888170d391e0e8ce8782a3630164019806ea35f059c06982d3000146b602c914ca29f0e7c17c400180b200043ec878304ba0024001914e80030164395875700011e4e3c98262a3571d043d0c8050f41454600580ab22a21c323c5c7d90f1546a603181d902b145c68b880aa8e7b1cf405551538156454c0bf51a7a30607ba8d2c7270e65468e24e85490a6146862a48c9e852301ec14847398f761e9439c519f8f1646763ec8736a3371afc8bbc54b0f350b0e03f80e3058645da38cc7190f7546664da89e1170e047453549b5936a046c0908aa0936b285409189b4a32f126428891388e3b1c743e15195a1e615f28c9c6bf0dc9464641b87cf90621f3a411c82510451d0e3a180aaa31f1f2c3f1883c8f7f20c43df518d84060eaa8c5c6c90a9a1bf28afc0e122bd462623480c6a2db037c8b64811816202dc4085187843617441325185903a1dfa8c1c76d0e4f2074393517b80ba45ea8c0c0ef0b16083a8bfc3b9089545f63c3878f05ed45ee018806e8e6320bc3985179a1561f928a5c69d22961f928bbc04d01411e4e3c9877ea2d701748b551758376065c8b9c0ab011645c639d882d0e5d45be06782b305ed45b603f804301412d1e31c8b468e3302ac38c87448e7f1cfc055516b8436097a8b4c045219d0006037800102ad459e04482f522cb1cc43c7c82f0f1d458e23180c68eab1d540554753903a1d4a3c9c81d0e7d1d563a0875502ad1c5638a8792a2c31914571515f80fe06b44084751905a1d428aec05b0066034c0b3914d80de44fe055913f0e451d8e40287628ef745343bd515b8386055a8acc82d0ef51d7e417875ea2af11b42b751558156454e3af9151905e1cf28a7c15700de1d448a6c82d0e451d264178748a29720d440a50dd810a43728a4c7150f05451e41b87f990621fe28a2c78301561c543a15143843609728a0c2f501561e3489fc82d0e75204602580a08e371c6c408407381be01ca89ec6bf0e421bea89dc477088542be35f90aea1ef195c381479b8a2611fc87b471f8e3e1e6a89cc4b910671f0c373871d8e3a20a2390c721106544de0f3857ca26b025422551338d821b8a898c6bf0df91e5e4188796a25b1aec89647218e42207c373512f8d9a0fac273512d863a0cea895c6d70d6a0d8c37751298d7e1b9a893c223005544963e084b8a2471b2c37e4799906a1e62890c5090dcd447e570838314a1447631f83eb2105446e0a98348a2331ad41b686ee9033206434e5117891e1a423e0c8250f81445636987028eb71c743ad51138f7a1f3641a87cca2231f3441a881ea21f139c886c7bd0f8b20d43e2510b86ea0ddc19482a2a2130c3c17f80c6a20f1a14379510584560bb415151038da213fc880c15309d143fe35086f2a1fb0bac15150fb8c4a10a422150f98df219ec4198835101543de37190f58af643ce41188250fbd43c627a90ef892e12da876ce9b05664092875c08508d60efc21650e98d760d9c19c50e7816202d42b350e5816a030c10443ed80ce0fb23aac8050ea90fbe1f790e38bbe179435950e1863e0ce2112c0b9017e00aa111c223044a1aca86fc06708d60fb286ec46d0859436e3768526a1b3039c0e88206a1af042425750d588ce434e0e98566a1a3113c242457f8a9615fa867c0e7219b01840394211820604fa105c2110162082a865c6b50da61bba864c589218f119c24950c58da61b642fd50c385d219ca2b4c067076e0fba2b2c56901861592860c1d30b12119c2b550bf80c203ac03950bd88ca0fb285dc6c50a2e1b9a85cc6a30de542de37285bd216b20843f3c8310fcd42ce35190b18c661bca857c6e50df642b640f90ab906a20ca854c6c30a0a1b9a853c1130321429636286e6a147305c1be8b1aa1430dfc1c28b0aa13f2a4c1be8a56a13b129c254802aa1370bcc341426b844e0bac13550998a921274297509789f630ba84ac3eb0815) (ReplayFast.packedGroup 6 0x23b2931d22d13161ad43799263129a01f403c92912452257c940c63325014a46931898712994a0694888c4930f1f4c3fa9281079e261c4bc528ba45a1d344c552818fa21f048785263a4ae257c91c89910996125493187d10d9215443e4928109d21aa4916898b0dde48b44c5886902a60d9448a52818a0621a293fc54b0af9495e25284caa45b48b4410928aa45b1fe4940922d0f9e01e403e86f30d7249fc92b529f863e0de2940d281253b1b842fd529b8f7e1f9c2dd8697096d4a662a88536a5034a2c41087f9130f4a5c91c899100fa01ec31486232502261a94bc6b70de54a56129833ca5270c7c19e5247813e491a948c381070a23b444b928f863e48da946c09f031606d2945d23923262642944c7f50c154a1e1ec85caa4ff1aec476838324fe225a942c6bb0de54a0e14d8378a5032614304c6390c1149fe0c5927d86ea49ee35286f2a4f3080c1d45277885214fa93ac7dd0af549ce0c58540a4e343cc37345338a9614ca931c07900fa12542529262a4df01e403e92290932449689287d0a4db189c379526b861a0eb2934c6b723c9499e09b84cea4b716b42d5802aa4a7142425c84b7022a0f24923c1b70896076c23b8582a48b129429f5239a4721f4c3fa924524a61bcc4c286b7248d491691c87d30fea1f44411862f12f2490c4c2925b2489499603e807b0c11498e29a895e8923196c32c80c724be12442c852618cb6031a92fc20103f6031a92ec1390679496e35e86d30dca262a91cd25b12be48e44b6855924be14fc382869f24b9497e91c896d0ab2472292ec6bd0da6262c91c896d0ab210a44c2925d0ff6208c37984310b1a13c4371525da48647944bc525b80f201f492cc49d0a69495e4af92291299495614d861ca47348e403c807d24aa261437986bb0d721a9435b88ed129a25e41c19243112e1ffc1ba87d5031648a44af5255a472494e37986bb0d4a23b41c088c524a30a6c1b9524f870a0e0c46288ed0536493618f8372a4970c243485239a47218ac4c3524984420a8a923d24312f1491631388c5070223b418f87030c1e0dca921c07d00f648aa91cc677247218cc31288c5070223b418f87050e060dcc17684750cdd4906305923f8dc648f641187faa4770c041d35239a46a1b4c4c586bd0d5601e41ba923912be062c44b83850c66231291cc4fd246548de0c58374a46b1a7c3795233a34648c63e8922f90461b9a916c07d00f618a43108979130a48ae2cc860aa453126429a40078e7e001c12f522780fe0384063517fa2fe10b2901c0ef240547060e980ef238148960cf8088a44716bc30d522185aa0e7c90fc7430f3e0e4290ec0cf0076209290dd025205a101c810502587f610048125219810215742ac80c70032064290bc6330891485629c90a6a34f0e7c0df91a6a42707241a38156a3e3188c8f84293854e085c14951ef8e961dd438791ef025947862db91e0a11b14a42b3507b88ce15b283bd07b08a6117483b507ba11a114483d52118b9a0fca343c6870621454e35c86f2a12f065c84b43c387860f0435942db80f60b6c8a950d9836a4362907c6590e011dee10a91b10ef60972906c31d0671482e1db90bca413162410752078c4a187a346c68d0de54816065802f00dd480e2c4820ca40303f40bf51ff8c561bca86dc58b21b547f60e2817ea3f705648fcc02707d947de0f8876b81161cc43b551f5877a0f828f9c47107e547c62d4861ea3df0f3411f51ed8e961cca8f5c10302b147168d78492a307460c0f851bf876e11c41f65097855e425a8dac3e10c5e111a8d7c68b0de5467e1db83eca30f18bc221474d8d6a1bca388c74d0e21088e1118256a2fb11043794047808e43328bac46507e90a4e168917d0525459e31286f2a2bb17241f0514f8f961a728a2c72700dd42862e4909f876e0f8284bc039042e02248cf8292877b0ef41dd86b2906b0b4c418c0cf00720acc416482f809606b44184357a30a09721a7c34f0d560d5a416c07722cd1d0603b8740904b01dc8df481d80ba45123c9c05d0f25206e066917487df019c1f74819808a433240ac1bd22b9204e16a914e883b01f420e480980be461a403c501212d20160de91c4900706f48d747fd80ee46d2037c05900dd05fe03c817e84bb017412e408d80ee0232047c077011d0a4e03d8292830301e40c0418380f2060a044c0770111106603e841884c30174130426580ba0992131c05d04c5055e02d8156882f01f420b441b80fa106a045c07701151fde850909e8fe7209440c47e9904a1fca3e4c8250f911d6641287588fc720943f4470f903a1c3a3bac81d0ee91d2e40e874a8e7720b439d470b905a1c2a3d7c82d10051e9e41687ae8ecf1e9c3b347e18fc61f823eac7e30fa91f2e3f187ca8f871f8c3e147ad8fc61eb23fac8130ff91fbe40987f48f57204c3d547eb90261faa38bc8350e2d1f6641a87f68faf20d43f747a58f4a20223ddc7a50f751e763ec88068ef31f643bc4387900a0e1a18dc80506351e5640287d68edf20143b7470d905e1c323b9c82f0ee51a7640d869c8e2f205434e43878f3a0e1a18dc7950635002e38b800a8e271c4c00547118e22002a387c70f00151c36386800a8e171c2c00551a781a601648d351e9838a0b6c1c8514380ba450a8adc0fd00b6456a8f1c1bb23c544160419104a1fb020c87e50bd80ce)) (q (ReplayFast.packedGroup 6 0x140c27d8860a76f0db49d853b580ce018c0308e3d1b6a135c71653b1a71201849d78e1127124ebc9d853b380ce02fc0578493211e100484053b180ce4154200904aa75f02fc05d86ef0da615b29d6ce0f02d236a29d4d3a7275236440318061275705846d453a980c64e9c0308dc2a74f4e9c0b3816d1d614e9e75e81631e1d4e966d881611b314e8e0b18f469f27059c7c953a1817e02bc3158492a73f02bc05f91c4a73b0db4107492f925e1f6a9cdd3990de54e263769388a733003400d862f0c66095a9cbc18b0361241648781ed1209215642d837b10a94d9e0b3816d1d6d4d969b29366a71b0194031832506b14e269c680bf015e019c03180610be617e42498f47208e38349c881631dca131c9c45395868e21629c9c06700c601847a18e0b02ce3e329c8c3eb10cd4e3600e800d0bf217dc1f080bf015e124c9c6538fa71238329c6c0611c1a019c9c5d04727130fec81e514f8d9a453c897533d817e02bc99e510d892e4e248869102a7130484476538785a620729c2c6ad0d6208b29c1c32506e94e060ea8158a6ff08549bec2e104bd11ce264814287eb11cc1fa537b8db61c0a9bcc2d7019e1cfa8d5c1cd05c646aa9bbc05b03961d0a9bac3c70d65099616c826487271bd470c839f07254dce35d90b0a6e308142468590a6df1fd43e9536da2fe111a9b5c36107514da60ac8358953b4da49b589b102422a729b5c11b024628429b4c9dd14ce04745c15367909e21740918854a6cb4d9443d812111094d9608e811b11b54d8e41087e70b754d8636b83650ddd1a6634c8332a6bf0f3c9aec5990b754d6e36d870492f3152c4bc86970d2a4d6630291470df125e62a58979269d4d5e2839355879e4a6a259c697096617029a9c42908914a8e31c8599254618129a8c32302660cf29a7c54b0a5d4d3631b859f0c094d2e319809f05914d261d382f10cf9410e8218e1307f641329a3cde11fb24d161fd8fdaa6871f8c40751b580fe020c31882530595008e042807f0046003c8da8444a1ef1b6487b5341822a12e299fc1531e954cf63448492a67742ac37d5333810a020c8f8807f0046003c3129332a673151c31a8706a66f1f0c25b53358f8a440a997c62b265d4cce1f08448a66318d4381532b80fe0204995532f810a01fc2458446a65b16642de532b840606ca994c6c5232d4c9e2859325893212e2991c08501024c6a88dc6d122354c8624b84f909714c7e368815309f20474274910d09714c7603f808103654c6e2528544a633151c29845dd8bba1aca415c08300fe0c0416443498d8a0d2438fc6e70e3e20aa98bc54b0a614c562a5863920ad4c4e3f98838a623194c348530f8d261a5c2734229845208ac359530d8f9e1f742be530b80f60b443a1530980ba0854385530780fa116439d530585be073439f5303819e03646b85301842a08ea97fd2ff0ae615e47cf52ffa0e615dc7ce52fd8bfa0a8a97dc6c70df54be621a86f2a5ef03b40e980c6a5eb3b942028ee0a5e711cc1f952f18746407a977c37d18694bb61be8b3aa5d72d0c1be8c3aa5d330fc1be8b48a5cf311c1be8b52a5cb2d3c1be8c42a5c7126429852e18b864b7e85a86e4a5bb2d5c96dc37d18954b669668c24a5af309c1be8b2ca5ab2c74969c37d18314b462cc85c0a59f30541be8b18a59b0df4595523da47a181a965c67d25931c6c41352c790421efc25c52c58f821fea961cb6506f62f42960ce5b02d639028c8d1910a614afe0b181711e794af607780e11cb14aee017808aa57314b420b52b7881210147ab52b580a2050a900c1c32401459601c9164a56745143995203819600bc901819301154ac6312861ca55f1c3439251b3a3660a42940c5b124c71b74359478785a20bd43c38290a49f18bc2e55165856602348b282f6a47319e417c522d83aa042c0af499188d6498a4c5c6d706be1bba4c3c607130b0a341b949798faa20f43e987f50c7218144b6c6930df1192619283728aa7154c32486f892bf027c0db494d91da15343de892fa1561be248ac5970b7923b624b84f3097123163eb87e4912f1f8441e486986020eb2400c36b06751d9e1238338828f1afc8cb4141828e00440a041a580ee01e4916898b10d2225c46288010ece0dfc1c1892f11da0da418f833b022a06940ed83a8918b21a444b922d13160dfc1c28383122a24bc46288ed130a0da418f92430672094c4bc491590d2493c44b4869930e4a044af922d131648e44c8807900fa13c4957892f129a25b42a585330fa21f3c3e487dd0afa076c434849d22062454954c36307512536916898b2502257c957892f09e2080c28d8869129a49bc09092a911d94abe278922d131648e44c8807900fa4abc4b6851b10d2253436484970aa248a493787d102421f2447684e90292054c48a86d7064a0d7c1a952afa4722644278807900fa152c29987cf0fba15f40f68868a55b129426452ab863e0dd2940d22d13161ad494086f2a54b146c92b52918d6a47fa945c6210de5498e1df83f4930f4a94945896d24c648b44c58079070a0df41c09291112e24bc476894d025e44ac4c3850710d224544af818b02b6054c785528ba45a262c94588c5070a0df41c08897125e23b410192a986d20ea2953c6b521614a96462928b8c664a2a951c5bb25431f8c3fd498780f201f44c39228a5230e141c088970272) (ReplayFast.packedGroup 6 0x25a44b58501271225cc36086e3104e207c3d587c508160f241e78945099e1254897421f843e0fec0518d8b1b1a33e49cf4d978ba217c44b54d8d87fe02ec057806500c63adc7728ed510c2059c761820f06c23bbc1a3890e9b17087c1fd840107fe018c6c58d8d1dca3c0c37685871d86034c9b380651daa018c75b883f10de0fac26e84e507ce1b8c40f821d1d9a0b7c7774d8d80ca018c2c285891dee3b5c75c8ec502ce4e446c684cb0d521ac477883592729363e05d8019032210f40db4d8d803a00342f683e09b1733e47828ef9130310ec37945c5832e213a10fc0611b3a087c9c493b90a4a366a10fc06100ca36340318d871b2217146c484d71b3616146cc8d9308a20fdc06d83eb09ba139410f89811d9a01dc03e8d6d086e365a4c0c06100ca363416982851b1d087e0308d9b1b221bb40328d8d042a087c10e8d8b0fca207c2e485bf0dc62602766c1bd1039087610f821d0e2d210637187598e2e207a2e2c5870b1216066cd83fd1b3105ee1e485950b8a16ec4b440a380c215c44658ecd014636649d0806119961bca051c4fb0ae24e2476688cb00ce01840518e29274243d471540a389f605ec4658ecd014602fc05780610eb2124c2c0475980c221042c0c2811bb105ee9c48ecd00c2149470740a39d9a4e2446580a309f616043ef875902f6208c9eac6e910dd43d68a985269c630acc41240a3817e02bc76680a31b73124c420d3a10b9e174e35c91ae8b9f0064006928502850e4e374840f0f5a20a20a5c0bf0176018426484a50ace38f41fc8e248147232c03080a309f638da051c061119638e4706938909e24f7c71083b10082052c05182851c01028e03180611b6206f40328de7042a036405181008297018403b8079107e36046dc81e703562102080c2d300ae1cf43a193870e1a45242e985cf01fe040412e87170296207c371886e814701940308de705a6018c6d881bd017e02ec02b80a307d2115c12f8e310efa1e0438687a101fa36e429d83930ad53b369ee8ecc903701e440d4e99817602bc0328f9b1fd64fac10483a3035a408c1cc8193106a3a62766c8cb27aa100487a8ecca7db1ec43be53e985be00029ecc285205d3b369ea84011d9a4f644659389017e02bc9f4849305023f34142902f10de01947fb82d300c63d9405d80af02ce3eac104820f032606b41cc88311d4d4fa69ea93890be20fac4c45075a0da4cf483a53d589f6232c05f80af00ce41fc6ae91c49dbb17c42494ecd919602fc05780671d9a3bf424980671dfa33ec8d74ecda7b2232c1fd840119f24e7c77a93e907b23b741408ecc9dbb3b749c493ed216243d41b393d4a7db019476a82d301aa018c75b93eb1d864d9c0de80011ddd4fae05d80af041d3b761428edca1eb43d437453e988020fec67c939f27c23c0a67cc01d001a1ae435b83e119f14f6646580bf015e4f647728cf723894f6646593d9119613ec6a2939f20a14f669c480670a4e131c35c939f2715457600e800d22b94f46959808aa3db067c8f648cb91961014204847908fe4e2403385251aba25f6379926912f94ef60b38f989327019c0318f1302c63b024bec62b132626744be859926c61ba28f2c6bf0df1232e27d806708f201849ee8e2a909718cc04f844a88f311fc9c483fd07ee4f644ce86e910421efc23c90f112a911e61ff83fd00c211e49e88e0e890312942b34479a71211fc9ec899d07fa1ba4414875b10960fdc1ff84790902019403093bd23ca232c6f48e2307b217ec14282810b9a380c6ed82d3042a20749f3c1c91c35232e9c4884b133a1ba4414875b11964796032806300c236946d5817907b2078c2fd8285050217346d393e31b45232e9c4899d0dd220a43f09137113a1ae43ad884b00ca01849e7817b03b606f44658de323ca4f962fd8285050217346fd8dd527c708549c348cb80c24f7c4af88cb050a0a046c782b11b154f869c4851ca7bf131c29353d987ee0ffc1fe806127b2388c9eed3890a494f6e1da8416a7b3007400693d70bea0f829d7c06500c237a40318db30db61bfc36c93b1275e386a9ebc62b22a54f5646788fd046a26029e9c2350b854f4635c91ff07fe0fdc0308e09098e018c6d48d9109e211fc9c4899d0dd220a43f093bd279f05842be53cd8fc215f28f6c08b23da04a29e5d3c31c154f1e9e3890ea793165c8a749938c5618944c953c18b2e16ea9d4c4051ea54e2648293890bf24ef26c9c0671b260ffc2028ef29b27019c0308d9507ee364a489c06300c24ea2482c063120a1bb4032834f120a1bb49c493c112260ffc202806700c63d0c81d8163098e3b8a9e2c13912370c7c19d4913920a1bb49c4806700c24f1423f93c9123617bc48983eb1c154f260a989050dda018c0308da8a78b4f1448753c788fe246a9e2c06300c2054c6d4414b829e052c8a853c387fe101481d53c18a3e24129d7c347122524169dc938927824ebc1b6836512094f0603380611c7a0ffc8424905817602bc107806300c217e49de93bf1b66372c0a98904a77f019c03183ff1ec2059c7d253bd90c211fc43653b780ce019403083fd081237929d8c06700c238fc2e88e2aa7134e249db93b1017e02ec057806700ca018c030820f050a0a042f985f909264ee471b8f651fee41fc7e68fab205e059c169883f10ce0fa440a53bb9e4a376c0b38f76a773))) (q (q (ReplayFast.packedGroup 6 0x217e9428019001a454c0a143b18d72050a080c48100c233843798397090201840d7814b1c1a17ac2638e210762018c6d885871b9206f437680651bce13c405e801b0c6618941518285050237cc7008dd900f6086c06c804107ce0402342c18b270517ae3768522872f120403380611c520e5c240806100ce382c3768e2d00c636b427880bf017615bc342886f02a617ac48e46858d861b8c40f87c509ce127442f8153121a17ae36d938c872f13c4030848100ce018c6d680651bca382c0a58e2d0b0e371c0de80db0dda15642f58529029a054c1cb891d0d0a24ec0f2889f050a0a046fe8dd705a6085412e877d03161d7c0c18db68d0b018403383611c150e5e030848100ce018c6d684f100ca37940d78e0b029638b42c38dc7037a036c37685590bd6148c2638e1d0d861b8c413881f0fde42ac3e2930f09ce127c030806700ca3794705839705a60a146fe439780c2019c0318dad02a638b44a2814b0ab2036c0de8e0b035e028c02b8019001a0e5c37e891f131e1cec3b48685120204f40c9837b03e51a1609c835b114a079449f439780c2019c0318dad02a6053471689450296156406d81bd035e028c02b8685072e263e22a847b0baa26842f8898e8d0b01840338e2d128a036c37c84550d092516033806100fa01e4713853b1b6d1a16030806700c636b40de80651bca382c02b873b0e7e1da434283371bae010410a870e8d0b018403380631b5a06f400c800d027a064c1ce81f28bd7015c41f886f10ea1b0c8c9881f21561f1437e86f909ce0b7c1a3845509421d52240c4f1029606bc051806700ca018c240840507f617ac35c851b09861a148408ff31ebe161c7d180d302ce06f443786c30dc6207c85587c509ce127442f855910ea4fa437e468589e2019c03185850b163d8c7d3816710de1b0c371881f0f8a139c24e885f0a7e19fe21886f28bd70fec20283c900ce018c2f585850b163d8c7d38d5f02ce217437983cf1b3117ae0338063003200349c590811ebe161c0a1813f1f460cdc0c980d302ce06f42f58fc68903052c05181af128a1614033801d001a12042e993c3207912060d7814b014625142c285871b1e12042788d970d72146c26386f310de1b0c41f80d300ce01940318e9d20ca3d547f583eb07ce13743718827103e1c6c10e8ecd05c20b4c838867f0d0a21b274ec6c307fe1b8c410881f0fce1f1498785bb1b3318bc4324d9781a6019c0318019001a050c09f86bb066e064c3798d931b320ffc7a98d971f7d366606980631eaa3f046cbc1bd0bd5364e00e800d0c5e0f826c7c067003a00342e989699f320ffc7cd4945803a00344a2896907fe174c6aad06f0b163e7a4b4c067003a003483485d3898e174a4a2c48100ce018c00c800d01a62514834904b1ec6131c0de8143027e0cdc0c985eb1f952516069848109e2019403183ff128a25a428d84c7107e21bc7ac90411fde0fac1f386c309ba1b8c40f821d1d9a0b4c4b8c285204d25a605e8019001a006c2e28d552082050c3798337087e18cc3128fc51d3a2144151828505660abc80145c5803a00342e2494581a6018c00c800d20de3d9c26381bd22ba04fc7e781930bd7460c8d84481803a003424084c70b8b49a41f0448180ce018c24083ff20d23d4c2c393bc890312048378f550b0e059c7cd44818b0a162c7ac81671f3d087e81e8585208105ee05f80af1db9052e9ee821f01464e244b980bf0176019c032814b07fe100424083eb12d61b0c3718821104e1f9c38d817b0b8a15b436c85e90c6a195c33d89708b8b17c49d9414b8b8a087c051938912e606bc05f80bb00c601846c78e3d1b66052c26283eb12d615b426e84e5275e1b8c35c806700ca20843f3817b0bd21acc32e831312de205c2cc83d912d1171610f80a3271225cc05f80af00ca01844a2850d1b2637a42e28e2307ee0f3c71b85eb12d11716051938912e6251428683c90b8917ae249933d0bd64ec44b54d9381464e244b989450a1a087c1fd89450b8b1714374448187f60ffc05f80af00ca41b47f690751b2e124a10fc0a3271225cc05f80af00ce018410f8481128a14349f08e2b20ce10141e7907f1b2625a2240d3dd043e02fc05d80671b1e421424084c8843f028c0d7806700c2087c23b8d99098e362c6c78e2b20920a042df8285205a36749df88609b3b02ec05780670412083c0c981ad073220d47514d99803a00342e9c3e10c5e173a10fc0a3035e007400685d307c202fc0579389043e364e2fa84928ba7028c0d79389043e02fc05785d30925363e0518d8da71214044b948e3911a0e0c471421f92e6019c9ef821e9b17019c0328ff5276e3fca2dfcfc908123f1a10fc50120fd06be2df821f00ce01846ca81af1dfa3b8c6c98cfb00c63ad40328ed3014602ec057886102ce3b0414082850412083c7658edb03260e6441a86f3088239522dfc21f00ce01846ca81af1dfa102420280d71b2601840338d9500c63ad47808eff0b0e3b040b38ee30dda0194769886f0b7e148a2e2c8210f7e12fa2dfc83f00ae0f6443286c30dc6208440f87e70f8a4c3c27385bf093e12840198215255e46c20d7c06100ce087c6ca8f0100c63ad46c585850b123bfc0b584071de6140427a886f10ba4a946c7843d00ce3aec76081af0b8a39526c5c0a3043e11dc05f80af271225cc24985f50be2) (ReplayFast.packedGroup 6 0x21bc0bd849310da1ba42c58827103e3c4438d80d303824e442e684df09b208749c3868282f7018c0328f2909161a247ad85d102f6219a6f5c1670b8b162c7c5439789a60e5c2e2497d80c601840e081cb1b411716051897d09a617146f58df309c2018c75b843d0b16390475481c11bee0a147574df780c601846c380cb005e01947568057127e0a047554df39bd625f40d780a300c613849cf8eb69bd7028c4be806300c20ffc2708d868e331c64242497d8b8a06bc1e484d309e2028c033890d1bd63bf43768df308fe25f26f9c06700c236546fb86ed00c63ad40e5845301ae019476980571be61cfc3a291850f76387c24286770bf61734140825f042a3b2a70fc5c91d96085412e83471dd937de03280671da60b4c1428eda9be7019c03b807d1caa10dc77d4deb872e134a6dbc63f0ba9367638e86e89b3318fc1c592fa8b8b06bc4c084d300ce01842e284c71af7364477183ff1dc925564aa8e0b080e40ea4aac40107f23822422c6c30dcd16062bb886089a7028c031806112aa134c2c088451af636642a3858d277135ee033806100c635ec7154845928a019c0318db7108a102426a8f5e908b019c6c5854700c641fc8168f6108a60b4c14085bf0b1a36747d28577108a20526dbc06308020ffc2708f6489a7018c2698db707f610044d08deb13023d5a6f5c0a309c236de269806700ca36dc7fa8407121a3fa26dbc4d300ce018c6db8d051ec2101c4c08f529b6f255426980671b6e486c69989809b6f028c0e584d3017a019c02b801b05a636dc0b58d5d0de610ec83391dd0862485c75190790c4a1164151921d1bbb0aac8094db785a6134c06a80a30396000426a806720bd134e051806700c601842698e2b1b3313846d94d8f80c2338c37944d38146019c031806109a635ee26a8dac8b03019c2c08d7b1dfe102477e4d7b88020ffc781458180ce01842c08d9492ab028c0338061050a25144aa8e0b1c1e335c1fc89811c112556033806312aa412426a8f4292ab25141fd84011342260481f494580ce25141f4c3e908020ffc82843e9a0921024823414b9aba101c6a741019ab610146a740a382020fa405183ff0802052c4aa828520a125561fd84011342260448ec285207d052e1f480a3029604041fd84011342255448e49a1835e354a4aac40107f602f4032806300ae006c379843b20e63d5c7f690250b1210c406a82d31f3a41ac0de86330c4a10fc22b82a31d362554807491d88020fec1ff806500c6015c7fb8d6520da41447b2902f0de60a0406a8fcd006618cc2208ea70566268449f40a382020fa4033806301462474203840920ca411c7af8d5b050205ac7e386f3050a40ac319844110a20acc750491d9b16019c031805720923d8483f8d5d080a035c83382811f9200cc3798285205a4be4319844105a641e4751844f1af5028e1f4810100c6019c6c78f61029624742c48fa502ce034c82480a3121a419c01a806f00c6019c7b085891f4a06f40b380d30e521dbc0fa8285205a365e1cf905e9b1f052c08083e9123a162405f80bd00ce363c9c9848b10da140443786ef0daa1b4c339886710ea18fc8264d8f87d2101c0a58101123a1624033890d1f32363c142921a9b1f019c0318f5300ca3fa4401834720b1255601785ce9243248417989549abf035403380651f5e3a0c01982b325661ff248ec067210a357c203840920d2260484043e98202019c030891d128a0fa47158d8b1c52100c70e806100ce0a046eb80631b5a337471480570de60a146fe92f9088218cc06e82d31c4e35f422780391af70acc4c7c9a110490fa64a2806100ca018c02b898f19c636cc6f48e3707ee388c1408ddb042a1bcc1428e03088218cc06e82d31b0600e415983e913430544428498f80c2018c1fe84d71b61251603380611c16383c1fe8e0c923b0404033806300c224747058da909ae383a49dc3f91bf9247e31686f2923b052c08093b50b12018c030890d0502247c49d8db31b96376c71181bd00820a1470180d9123a1bca49fc2d3042a0acc1f4c825011a0fa4399918504bd247603280611bd20b4c0338e2b017a015c00d84310c66189421f8e330546360c22b891c9277052c08093b5121a247c1408589017a019c0318061003624ec6d68dc702d20a146fe86f30c66189421f82a31afa1204428493b8b12018c03083f91b5637140de82851bf60364379806100ca378c1698dd5017a015c00d84310c66189421f8e1f054635ec22b84810072209248fc06700c2338c66e83f919b524762408824921b10ec2e9c1af0de50b46032806105a60b446ee448185560acc6e841af803a003435c86b707c104060a581af00c2120408085850b1638446e680610ba60a1470245d380c601846da81bd01b2018467283971c4a1bcc03080651bd60b4c0338e2d017a015c00d84310c66189421f8e350546361422b8df70076173e1558824872f131c2e74101890206bc030801d001a0e5c0808e3907ee174c7124101835e052c24083970b0e04041fb8061003a0034486891d0ba63822486c06500c2007400685d31bc5173e48685ce923b018c030885f121a36ac6e281bd01b61bb42288061123a37bc03d862f0c564f9248ec0bd00c2006c48e82a30c42188c30893e500fa387a48ec6310c5a0b049f280771af524362638d928763006400686bb0761)) (q (ReplayFast.packedGroup 6 0x5b406980311a1610ec74b84071d46161437684d908620a042f68e9f00de39f426d83b326121c8a685c06719de1bca67cc1950326019c05d8019087a33e40c88d0b1a9e4772685c43300ce101c8ee86a31aba161429f4cf980ce342c8ee47a18aee232a2c0c19f0b011a1e057800d057a02822f5c07b04361c322c0c0cd01150b8608a81b680d700d403080671c161604714806b1c56100c1708e1c8b9f00dc0cd812885c3019403380611bca018c6d682851bfa0b4c17081c91c2d0b8603080671c52337408a80bd00ae006c37982851b2637f426580dd2166189497c84410546389c6be8df1089e00dc2e7406b80c2019c2c08e2900d600d40318dad1c1633742f5815302c205446e385871c5a1bcc319845300ca019c0308de5017a02bc67c87a105a60b7c1708dfd25e21a1c71747a19b1a019403380611bca02f402b801b01561cfc3d09185228637c4151860f1c5e46ac70b4d8d817a019c030801b00f601f46f88e270c220a8a67cc0bd015e019c03080dd1bfa18ac1d183108bd70184033806b1c1617ac28d806100ce3374379886f0d86019c03080bd003618bc319862510ca214443582a30b3237c415690b68e33067c8fb4581806a018403380631b5a01ac2c08dc702c203d408a87191c5613d442e84d1087a35f401b80cd23d91c6601a806100ce382c03080670b0a38b40318dad037a01946f28cdd050a37f406c91dd0de635f401b8df28b03018403380631b5a16242c58e2d09aa38aa269c6ad099d01ae0308067006a01ac705439789aa13ec6c6406b80c2019c0318dad017602bc9dc8e2b0a4a4e240358e29072e4e746e3439782c21602035c06700c233749cf403589a601ac8e780bf00d602bc1cb8493006a018466b91ae872f00d41cb806700c21c647058e0907ee3832665c06700c237146e4882f87ee371a38cc4d300d6473a051c3f71bcd01ae01a839709a6028c05e806700c6018402b801b0ae201ac67c8df7199638c470e8dc71b5a36542c586f3039638a441784531afa01dc01d80d1050a37f41698719104a19e415282ab1c5e37c430782a29c6338c42c58e3580c2018c2708da09c6313846f54df799f200d41cb84d300ce01847058e091b860fdc2c58e0c99f300d40518cf900c2019c705806309c236a267cc06b006a0e5c0518ccb19f2019c0308e1d1c6235f401d80cd0382076c2a38df70b2138c60ed85471c3f47742c84df78de637ce05e806700c2015c00d86330c4a10c41518e271be2116416c882505560abc6fe827b1bad33e6051854703b60e5c01a8df30b2201ac0e0843f19f1217e169885e9be700d466586f29bd7018c0308dab1b730fdc6d84ccb80c2006400686bb0d72050c6654d25a59219ea67cc4e10581217e16c8dec89b31bc42c891af09b10b06031806100ae36ac6b7803b019a0a041428da3127e369a035c035072e134c051806700ca018c0308de51bc236946f1845d03960fdc6f3858b1b7e01840328cd3017a015c00d86f305020a143198625087e373c6ef82a31aea010406c82d11c6100d6269806700ca018c03582c1080a00d47ed8ed31e563fcc6928cf90b163dec0b386f305020a1421f8d5f1fa900d6035803500ce217c67d86f290cf04043794803868e200a426c1671093460c037403580d600d4424821b042a02f4033801b050218cc31282a31f6100d61608035080a01ac1cb84d3014602f4033806300ae006c9c58f430862138c0e5904527263e34319862500fa116406982a3200e0b648a6484989a61bb4160803500d613c405180bd00ce018c00d8281050a2124426868b086218cc3178625087e0a8c2fd84db0b9a219c79c8f811ffe40a40e580d305b2116440e486780ce018c06a82d304be1df48ac91490e621c8c03788671e42211c7354867a6ee059c22c8fa0909b151c2c8852490930b04202806b09a6019c2718fc720560b04202806300d6019c26984e31ebe00d427880a30a8e0354169862b09b217342f6825f0efa452439884db26ee116483b84391d42211e159808c89c7162c9d044db909a211c37488210c4a1fe4921884889b318bc2fd42c18146134c1cb806b00ce40ec77984d9239e41944338f991a9e1bcc22980d700c63d4c0e580651fd2136c0a9828520420b4c160825d042a0a047df42c180ce01947f482d300ae46148a4873f261601dc8068e970582457a26dc39700d6019c0318f530146136c27184d3207613648328d4f0de61bb422981cb00ca3fa4278886f0dc6207c10e862b107e019c06b80651fd20a1481093870c5e17342fd48678a8e076c2c844d9872e01ac26c93a100ce353c37944d9872e01ac03380631ea6134c2c58f9902ce11dc81d84f108161bb41d8c7ab10de05ee41386e880d70e5c269806700c60fec1ff817b076201ac9c58deb1e8101ae1ff83fb01460e5c031806b09c23d52035c3b102f60fec1cb84d300c6162c0358eb302ce3afa035c4d30762162c0bd806d00d60fec1cb80a309b2138405144d980ca018c02b8f291e22070442f843f1cd20a041428f1f127e3cda1d8c17b07fe0fec1cb806310ce13641d8816719f23d521d8c3b119f23a647e08337273533e605f80af1b71219e033938b1a7a4e7a0bdc0a309a60e5c1fd83ff09c205ea26fc2852045136667c939f1de905ee22e84f1017e02bc03280631e823d5479486ed107e) (q (ReplayFast.packedGroup 6 0x45ac32582a525fa4012000c0bf015e019c0358001001234fc05281572786411c11ec58b2389055e004806b006a018c0338f4302c603d40188001014a055c82380d7047a161c161423d80d600240338035006200040318f4302c602940ab904701ae03d411e82c3a096072c229806300ce3d0c0328fdb00ae0d3c81a82df068e210c3aa423d8012019c0358035006200040318f4302c602940ab904700ca3f6c2a388cb047a0d1c11fc34f121d08f6033903482af018c0338f43017e02ec05780570b160404249933d1d1e10bc33b868f209a01dc065904500de406416b845b0e461c94395873b0e621c540e582f920960e6490140a580d6018c03380091e8634fc00083e920924e7c2c484d520950026035803500ce018c1428009014a055c95f902d081240ac03381011d16032c03380631e7201947ea82811f6a342c3bd8347203d055e0528009000200d4035803100ce007400680d5047e058c07a81570202362c169917b0e4a1cac3a487730e2a0a042df821505860f842dc82b104790b0e05d80af001a12c4094819301420a9417a8399040d055e11f816301aa00c403382c31b1645ec39187250ea21cc414081571d42102475142c3885e058c06a81af006201bc39187250ea21cc41408d5f05a6055c16191af2191055e42381568587019c02b8ea51d3e072c983423f81aa00c403380631ec210240b88f5f00de1c9439881011cd6023415982811e4104060d791dc814b00240d7803500d60004142806700c6052c3768281014a058c0368f5f1e723c847a7810100c6019c03281631e5600c4057805700ee0acc04481930236475c9808f630eea114c982408985660854169883101120e643998775230a4c0412e832d06820dba08cc1af22f904068be8e6a81130acc04440a580d600d4000828500ce002437684f10062018c05280d700de1c8c3a8811902023ce407a9213203d04660338281050a00c40328fd500c6019c0328f2b01ae20fc02b806f0e463f9c16a81c90e76113c6af84371fe1040606b886f107e00c4033806305a645ec39187250e561d448ac87730e2a0a0408086c50dc6209c3f78157042a097c08c8f4f01ea4c242d085d5247219e41be82f682334564169821504be20fc033806300ae0d1c16185d50b42165c984823d047e03dc15981191e1239ac0d4884e858748e422a83890e75055e03380631e423ef407a9212820321641b0835d10a90296035800100ce00240d7814b0dda21bc27883c9050a01947f9902b08160b4c06a87ab104e0a043718fc70d8a1dea004c00100d600d403380a500121bb4292806b00ce00d400080a502021bcc01a8001022a055c10183970176006426786b1094a07de0c8837482af00040358067006a029400486ed03ee058c43780f509e200c408a80bb015e081c0c9885b0dd2207c16187c510ba04a42678747092a1ac43a886c309ce072c0ab834106de0a0419e42c38dd220843f382c306fa2142161c6310c4e21949af886a83ef019c03193a91ebd02961428067022a02f400d80a50296486c0fb84d1058610fc345862f0c66189415184d909c6230445b83cf09ea419a271c067124213d46ee8ea289b3080c1cbc36726c90b0e03380a50de507de03380a5273d052e27186f2814b1ae486d814a80130024204840720c90026833840520fd000603380011f1a00241428f80801300d4033806300023c4c07a80651ef60454035899322f61c8c3a892131f2d000601a806b0062019c032806301a605b426c800105860e5c05280a7037a06fc7a18f2b1ebe3ce4202840905b245ec7a98f610e461c94394872d0dda45643a487730ede1eec0fb87a1096204a400480f904ba0d2443747a180c6019c0328f2b003a00348ae83e11e4216e410a848505e608f21cbc06b006a05b4069803100ce019403187a11fe63d7c81580f522f61c9442687490ae204a41cb84b10a3e41fa3d0c06b006a05b4069803105b22122161c00100d6034c01a803100ce018c16182d9050a22347a142d98ae21e82161c4d900ce0a1482341df8962147a000c4d900d600d40b680d3015e019c0328063001a064c0cf81df1fe63d7c75081bd01420a9400082c305723f1c80891b1042a0b648d9400180c6019c7af80651fe6342c000905c83bf00d40cf819300d605b40698067015e01940318057001a101440a8f431e5639ac7a980a1086e0a941428f5d1e72342c03e844f22f61c8c395873b0e2a077c17a4815832600d40358405033e019c0578065001a219c7ed8e831fd20284142843708823f547f8807d089e35f43438faf1fce0b5440a4d7d850a0a041634867837a00d40c9806b033e05b4069806710ce3a3c1428d0b00023a52433c4d900d635f4057800d014218cc033843710cd35f6057800d014218cc2e984429a17019c16982df203d34168bd82d3227d22360de884c89b71e8444644d989b606f403180671a0a01ac01a816d022a342c37984d9087e06dc4274d0b80c6019c682939e89b701ac01a816d01a600c426d93a11a1635f43794d8da34a45ea6bec11500ce018c35b81af1a0a353c67781b701ea067c8f683cf1125342e9d08067087a1bcc35c86b51a9e101c28e8d5c89b701ac01a816d01a600c426d8cf9a28a1db226dc57100d600d40b680d303e21366033803500d633e40cf80631cd603d40328e831d1e) (ReplayFast.packedGroup 6 0xb440a783c909e205441d8840e82a301ac01a800100120034168814f00ca054421e8285047e16142708f7f1f0e39ec06a821e847f00d4000800900d60034168814f0dda13c411f42d1801201ac376800d035e13c4000803502960a04168816306ae08fe11f90f327a90d5e0b1883f006203d4032858707ca13847fc8fcf26121c8c8bd828520610b46004806b035e052c006800100c20b442c382d989c238e2168c1af02960a040308dd900ca379c05d80af27d6082437982850732064c700883508823602161c499096d08fe278858310c1053e032806100ae058c6df8dc9087a0a146b88dc1006e4c0c0a741a189c24e2208cc7210df1003601a811902c20b6406d81bd025200320abc16105a608fa094c0370e31003603580090dda00341ec8522801b00d408c816100d60024376886f107e036c000845107fe13c407a801d001a0f8425883eb07ca139426e86e3103e0a040ab803d05860b449848747034204a2168c06500c211e2161c1bd035e019403093e322fa35d20abc06500c2373c142821d1ba60b4c766411980d600248e7815700020ffc03580090232161c22881af00ca018437682810de618ac22084350b8e0a142fd8d751b0a35cc6bc8d7f0b9a072c10a80dd05a601f440e411980c20ffc08c8d7082af000422883ff08ee01ac01a80f5001202f4030801b010e00dc0688157239e0b0c22386330c4a0a8c1428dc105020b42161c58701a2021c22883ff08ee02f400d84470c661894151807700ca018402b8281050a0b446ef8e051bfe37b442f81cb076a0b0a168c06100ae0b44240898e829f0e2410a82d3108e24fc399814f06ad11e61428dde847f036c0de8057047e0e840fa440ba292097a1f4c58521190f9e29d8190872f1ae428e4389850236f217cc6b905eb1ad428e42c38bd61cf212dc2910f164c2a11fc76907ce1cea051c06500c2028c6f1421f81ea45ec3918751242600c402b821f05023dca11ec4e112e1001e0de80d322f60b4c391872722b20fac1f38006843f01dc10f415187f60ffc01880f500ce019402b89691efa054473b807701960a047ba821f842a46c41f292ae82a305441408f7482a301947be803100ae085421b82851f523e0c03e83b5255e45ea052c4af0d6501ae000806b07fe1004052803500124f640328ff702c603d48bd87230ea2484c83040a5806a01ac0b18001014a20fc1fd840100ca015c1f381511fda24747ce902501a606f468240a582a202942c4806b00020fec20084e120e50546000806b08020fec4d08980814b000427080a500d600d40b1938910dd0296000806b08020fec4d080bf015e4714000806b07fe10041fd906d006a045405f80bb003a00341f584e109ca423c37185671052495c3f083e10af617b44b5406b80d6135c000406b80020f9c0358061006a02946e580651bd2002411f883f037a018407a8057047a1d5406c8150814b01ac0048001006a01840528e3707ee1144711823d04b6087c9f380f500c2015c3aa807700fa360c21b8e3284b701840328de9047f0d1c70d423d80ca01846f482d302a1087e03080dd02a30a1470140a580c2338c000939f00c20542035c06119c600240008035017602bc0b08dcb00d6388c1fb8e37014a083c0a8c58909c238f2052c115273e134426c406b80c200d467180651bd204540358e37014a386c1a386f300ca018c6c9862b09964f1c35486b106b1029601a811500c205846e58ce30176006405282030de6364c92b84cb032204063588374814b00040308035001205846e5806b1c6e11440328de9017602bc02b82070326363c1428e0305a603742208d8302a201dc01b917280d701846718980801300d4030800900d602940b181651c1d0296035800100c601846d484011e9101ae01a800900c20004031806b1b5234041fd83ff1e8226049d1406b806a04540048913000201840b184e11c22161c48285248013018400480631b52000427080a500120184000806b1c1a251403280631c22161c23c823f00c2018c6d480651bc20d1c70340a5801201840358e0d0002114401a80631b5203d40328de11b8620fc06d80a50ea6484c70340a580c2018c6d481bd00ca378402b873f05be381a035c0610012335c05f80af238a018403180091b52000426b8e0f09c21614708400980120354065800107fe0fec035901b202e0404744406b8012034c065800107f6100405f80af00d61a3c24980a5087a171481f40a59cea162c749406b80ce00041ff938b0012032c7488d4322f9002601a803100de002403580a502af06bc97c40a5806a00041ff80631e8e03d40328fdf0e4a1d24391803100ae413c03e83b5261217ac7dc900922ba12c4094812b03260cb43439399088d01ae004806b0e4a1cc439187af006a00c40008401017e02f4057806500c6006c08080a51e4e3d24733858b09264cf421786770d1e3d340468f451e6a117c2e882d70c96180415285fd05463cca052c1af0002100405f80af047a00049cf858909c24152035c90d006a018c41f87230ea21c9400083ff0062019402b8f8f1e8e3f7c40281bd01ea0f941f3870d04b61cea004c00107fe0fec2008063207e3d0400484e1043d002600083fb00ca3f641ff903d0e561c5439187af22b202fc05e80af00ce018400d8493267a19dc3479043202e117c2e882d705ee))))) (q (q (q (ReplayFast.packedGroup 6 0x213612582cc909321241c1837b150d2126530837f16d90e5e535837f16ed0ae609182b885b70e5c16d48478e0e1c1436c82f886071b4c382420d841a10842128085031e0a64000882d00560c0c078824905990c0e225805506060b32106c421084a021421b8433013a025c10688e3105b0a540c680c6841b0834416484383b60eaa416c085031e0a640158813910a0e0c46d42b99d8a3c0c2bb8f06841b0ae40c7814504190e5e1c1837b110108363798397041915e61bd8383152115ce1768670872f0eac0e78208841b1ad40c6820d072e15cc4168d648aeb29b43048a708ae713c42ba85730af24bfc25a8ec68aeb204c83785751f3520fe35f86c516d520d689490a516d520b668a85771acd19d62f88674902b1f843ff4813896a3c142ba8ec285b721ec1bf88d4838b071416d4809819e20b2094c0cd025120163638db68ffb01dc9bc47af80ba4c123d5c6c912991e860eb92188f1703ac40c42d98d860b62057c627015d173e07b85ce8f0700e442347598c7225e23a9c03326011d46068808a8e93125c98f472d806e489238ec49d25311c6606c8812883b115c20e468b85ba20220bcc44f02f1053e0eb814e87cf075c1f340a381c6028a2c0c0370b011a1e0e881588cdb042c9c0466b81aa4c0a32bc38b2245192e06587fc8c2b075c90a45eb8c2a44122e9c04d04ad171e0c585410d620de21f2c47505da031a1c4c3e5071117161bd8381116116fe35583728b430bc41d544e58e3a42a2271c4e31186188c46344e38c62189c4bd44df90461b9226ec2030b21136e0c5821e89b31aac1ba4481860246321f2c62f07ca18cc1c088c287cb0f94319862b08f30e04466440f864a0d421fac12126410f9631283810c66231c92185990ff61ffc3fc88230fc61f84406935f0b760dec45c83c911620ec4468836d07ca13c428d88bf08fe160c34181db05e20eb21d8c6c30dc90e261c48633115618bc31288eb076223d21f2c4c90d521bba1d8d2430b321fec15887e30b790e8e918909887130e2431588f88713189447a8389034a0e8c92185ed11d50e8e1c481a50c4a23d43fc880d0cfa18d431c839312050e2631288f500fa18dc1c4934c87271b6438143898ff2203433e43578d064b2437442f988de0bb430b866e84cb086c13242d989ee125c27542d187060e1457442c1935a14344dc423fa74e383a11ec6cd0d861b246604227842a0b7c12e421f894a15020d7c6b3077a06862d9802a82331afc08c41798766105a0abc5e307e9054611390fc829f11b429d856a829718942da84270c3503ee07d8c0f09ee30ba07dc4f309fa306205dc66b018a19b2057c29b058d028e15c806b809e0282033c07901fa070c8a84057807e47ba024c4f909fe1414630403580924332006c6c10b2e4d8c37240098eb21b92003c5d126f90006004800700020034200806307fe3d941fd8f570876341c379400d80c601846668db307fa0fe46d889811b5500260318061000e002400080bb015e019402b803500ce33346d28da102964fac104800d07320e8c0c98da70502368c3798835088235ba033c3fb00d602fc05791c507f6028c1fd806b017e02bc8e283ff00c602ec05780651e5a3c54736828127d608241428f230732064c41a8f3a806b015c03180070012000401a806500ce00c41fd83ff02da01ac07d939f1e5a39b414285811b1a3cea07dc3fb00d602fc05791c507f6028e03580a280cf00d4003806300c203ec6b7819f03b6015c08a81b709b6019c6d840fb80c2001c0318ccd0002015c03380a3a2fa0032033c06100c633349cf4057800e000401a805700ce0fec03580310b0a162c2b880630de6477421d8f111eb239a4069816d03821c62035c063035e340a033c05700c60184003800900023334379858b0b0a018c0308db512fa36840328da5087610fc160405789e2018c03080070012000401a806500ae00340338db11b4a114437682851b4e037405184351b5e01f42208633050235bc6d1803705660854467806b10a1028e00380010ba60032035c2d307d60f94361938704be1b8c3be881f10521c343e2875b01f605e40e084e880cf0004003800d001200d401883ff0dda018c0328f2d035e0a047918215050a3cec06a82d30de618ac2e385fb08821734736825f0f06211a006c0631bd60fec1ff8f54800f0004033806b001a028c1fd83ff02a2053c00389690b0e055c6aa40078012000405183fb07fe00340a880651fd600d40b18057000e137a0a7c06b029e00020a8c06b02a2052c2c582f882a30004035814f006a028c0b1800107f60034035800900ca015c2c2815102ae3fbc003823c82af1384000415189c23e7a051c03500020024035800d014605848e7806102a2332c2c3815707ee138471241578b0e018416c415180c2162c2c28e351b99028e03580010146053e0d08524814701ac00480a30dda21ba051c571107e003403584f1000200d408a806700ca018437093910a46138427284cf0dc61aa43568827103e17a438d90ab0c6a1be443a865710da19ec33e847707ee028c71281570b0e3712006c06b09e2002401a83c9001a1bb40a7816110de0e4c0a780d3006a00c403580090dda0584437883f079213c407a800100ae4e441f284e50dc620843f3806f0bda1c8c432870b0b3a16ea0a7c06b00121bb401a8001001a) (ReplayFast.packedGroup 6 0xf2427884b707c21ef402987cd036a05f49144d8f8932027c2088d8f1b2a1afc2868d749b2b027c6528d938a1235bc3744d8f89321d342088ca3198a36362a5934f0fa21f3c3e087dd09e615f425c81db022a257a6c5c29515a2213c4b08d55119b0dec61048cb860a0b32427d297051a104442788cb119a362c6c687f91ad620345c18b891a2a2e326c6c60b0b322ec43048bac9b172e445cb8b9b1b0b18246c0cd151aff1f644054d6b8932027c20887fb0ffe1f043ea922902fa06d408a84bd0792212c2318d7e9a2b18e4951867b079211dc425494d8d960e2c37d48cd813e10445ca8b87177e1d345de86bf129a05f4466494d836a04540a389e091b702141019371036616440c291629197211c427c295051a104442a88cb15a2213c5c18b7f171a236c2cc8d550c162db43fd87ff0fea1f8c3ea883b129a2e04245884b1a0b0f249ae494d8a9614cc32b817d27062d6a427c74d08223414245884b0b1a0f24278884f129a2084894888d175d34163a6809f0822341424c88bf1ad6340468a8b9c9ad72ec45d385990c161fec3ff87c11ad522fe5d78bc5117e2e92682c74d08222e445cc8b8f1736340e2cc85091a06182a568c08508de10b400e83b91a0a212a465cbab172a2e1c56888ca9aff10b40da8d7d804e00540a14d758dce20843df87cf097248a408a817d036902fe05f842c9ae30f1c2164d6f904220a43df8d6b8fc2494a680c49912021f443e787c10fba494a465c4110e9a232c471c48b11c5232e5de8bbf1742232c28489011a020f243e781150fba491a6aac0850612492c4428d05891e49f40c280c695a3027c208846f0ce21d342bc83cf11952b0e379869f0e0100262cf86c100112b063e187ec95271b642f441e9a52e07a248eca6906fe2dd216dc2db1071241624c859f0d8e21fc3fd87ff0fe61f541898d5e8aeb12643fd87ff0f821f5454941e98e9a07a414a80630822211c5688574905b24744164575851a1bcc3528575120a2b045618383154a33fc5534ac395860e0c2868d05111a2b12561c38315622b5431c85511ad52b065608ac307062a8a561c28d07062b4c5618aaf0d7e166424c860b0ff61ffc3f987d5062a48a45408ccb82fa4e0a568c46f0ce12b061c18ad0920b24146658383159e2b04685c4f71a0f44a4666d3551041332e1c18acc8aeb341c2ba8b8d171233fc5c545759aaa332c5378a71199a15d2665cd0b1996253430487ff0faa357e4c9922899972e4427b8cca9a172e645e284991a1618226aacb9717862eb424c8d158b32182c685c7ff0faa15442974d07977e2ef45ca8a6b170e1afc24c84f70dc620843df87cf152534163048d038d7e48fa680c901093214248924cff8c12333635f84df89be1fea665c5990c161fec3ff88230f821f5489486e317361a54549d229033a12e245fc8bf1201268641186e8921b20843744255921a09524c9c17d06e9263e1bd8c1492fb1fe44bcc80d0cf525c623f867a909b0c0442649138aa2244a4b5c6c70c7e1be24b4c383154d25365d8888d171925161c18ace9243310431f8c3c923b0e0c1bd8a9292270fac844490fa5ea3642486c38306f62a5a482c3831541240e0918121137523a631c8645176907a647481e8920312649a748c189324d3c35f88c089cf12dc27383f70af523a6237848911c70c14348488d8b3222349af48cb972a2e845de8bbf093214249a7885ba22612da403d235241d0e5e94d8820857301541f041e983d249f211fc37f14c907a61828063085a009c0c881cf03aa0dc444e82a5072e0b340f4837b0bf215e42168027002a05141dc83c7078a08fc15c869f235d0ae6359851d100e34546798d5319fe353469c803f033e0b54404423f85060a042928807047e27ec4d582b913fd07a62bc842d02fa0ee444e828d082207a4225874d10b61adc8d7485b90b646bc28e837f14ca299c5308507079e354a42dc8cb16d907a62bc842d077210445c38b9514d62ddc5d092290f9e1f740f44579891645fa0f4c1e90896215423b857f177d0e5e031842d004e06440e7817d07720f1c44e828d08220af4219924f072e21542c8857907060dec42d8a89152e2a3445f8532919b48a4460d1110dc90e5e14683971092232c1bf8a631182299a465cb6f16e6230691488bf8b324a243e9489d861222142168027113a49f2452c30905020e9a44fc6a506e922760c881cf07552216244846f0d21018e4428062913343cc374488da542182a442c18b21661502440c3eb0ba921fe2cf86450c1921ee31c8118906720cc4764875879e43c2031c06310d521be18082cc90d742e42a0485f8c7244f242ec721231520b6536837f16f1204e85690a484ab29c41bf8b7c841b09542e5406380c6083216dc8232325018e2108425010a018c16d8299031e2172031c6f30d3e1c1435a837110be1084146808508224dc4416806300ca0d6443586b70d6a204c1c188991126229444e889f10fe166430486bf092e0c54436c7f30ff521ae24588678a461632432c63f25f521860e780c690bf1084212828d010a10440c782990de61a7c382885f10bb20b4015848d012e164422580ed10b9217e35b86b511d223cc47e88db1202166435f860b09ee48fa42ec0550599216e1c1837b15152166532837f16e1215691a870490a34a842de484f8f7e1fe425b86970c15)) (q (ReplayFast.packedGroup 6 0x2b742848eb38b3244a441087e70ff216f4156922a9d5710445c888c11739382e7558e0b1d593abe1c08b569c1710447578e0b07022ce2705ce0b21313abe1c08b429d5b0e045964eab97622e9c7558e0b9c161f42755cb9b08224262752c38116193a861c08b009d3f0df45744e9d86fa2b7a74dcb6f06fa2b7274bce971d330dec1c08b0e9d2f2bac74ac37d16f935569a582951aa937ae18983728aeb018c2ba8dea9d1f00a41514e8b851a3a2a744cafd02a6274a2bac3830ae93a0e0be83768af302142bc86f3018a030c352910b06e6064401282a29aeb2cac4808b369a1704744f34579885a00542bc9371014115d63e584111a16018c1c282d115d615d46ee85ef15c5342e0318e89070a342c5754575870a2b743ff85750faa13c46ba8e829d1705f418983789d13018c1c2929715c13a0e56e890115bd1f2e31587ca9cfb2b6c1c28a609ad735ac3f64e7b864a192436b836302a20d4273bc54d0df139d61c28a689cdb1b5c1b183509ccf0e14533485587d6140442a4df7831a47242a048558dce209c3f785d48f9721543e5488d8b2e1b0485b486b862a1b3c38b47cb8f962234031886b1bed36be2cf864511011f2e1c187ca91270c341d347cb80c622346d744e78fc21f2c3e186c9092e153427343558dba0d52446d29711262234031886b1ccd39ae586838116f5399e73383810e9a2962733c74d14dd389e5a78e1b87022ef2449c88d00c6389c449886b1b51224e4468421010a399c735848b0b1a21ac2788e3d0916164454688931c3539ae713888d00c621ac7358381149e142471e4d8f9b1e1922735c86b1b2939a61c08b049ccf0dec7134e3d8dd238e64108e358fce4d7a713c88d1c4e21ac5354e3386fa2dda713c88d1c6a122c2c684f11c6610447134e3590d638cc2088a650a12389a719c86b14cd363e1468d8e9c4f389c9af4e3186fa2b82713c7e50fd61f64413922b051a171c8948a709c371bcc9b886a51c35389618686909c3707f488480c71c361a42446c063070622326e7c48b0b2122366c5888d1b9d386e1768372911b1bcc352888c9c171f8c9af488d882226144464e05978a19145db4e01a2c22baa6ffc6d30e0129261c08a4894bf29141be8a5e9bfb1b043724df79b7e298258ccb1907022e1a6f9c38114b137ae1c18d8a9bbf0f149ba4ddd8b3e19143024dcf870a2b826c0c37f1b0137061c08b189b7f0e045254db786f636c61c08afe9b5f0e1456d4da9870229526cac38114a1363636e840e9b170e145724d8587022c226c0c38515b135be1bd8a649ad71f0c25f4d1586f62a3a681c4ad031e1502435c18b10d5340612582c6993716fc382406380c6259a4c7c09d0591259e37989638d4a0dca4b0c6d50bd124fe4f390bb16d524162898519144d238e938857c91b70f6c93348cd86c20d3a427c7fb0fc64d720f4c0cf127d02fe3e7927480c707a4031828d0822213c47188cd120a02fc46d884712a20dec67f8c1a92a30dec60b48db817e2414466884f051a211c94b8411131e35ac91588db0c12362a46dc411245635bc35f8ad1146902fe48288cd109e0a5404f80bf051a104442388db12c2213404f828d12c6259c4a887590c12360462d495198d6166491587fb0fc625424b3c28d18ce317c91587ff0faa42624b1cc5518b236146274961813e02fc46d8967013e10444b08d6b2456258c304860b0d262b4451c49639936340465b4961813e25844b186bf0c121fec3fc8823101a34548908c7a92c7322c64185990a12182c3fd87ff10461f043f086e30d2a494a4b0cc97190e340c63f4905919a213c14a809f017e24144b0837b0e9a30624b0c411108e1d3446d8c7918ea315c3ac8c60920b4a5c48288cd109e0a342088961131e35ac4b1860906f648ac61b4d8b86f630ea6b7c37b1891263e1bd8c23183e36146134961851a10441818d8b1ad6182c2cc837b18712416466809f051a211c426874d082224146b5860b0b3232d43048cb8920b1d342088c89192a361464c4333862a0cca466c84f120a25844c7884f120a25844668847195a1afc568899b86f62812466c84f120a23344b0c295013e02fc42388db12c231bc6298c73233631724b0c09f109a25824b3c09f1099258604f80bf11b625844b3899b14521afc56840bf803a02fa4cdc99b11b632924b3c4991b25258604f8961190a324c46d86bf18fa142437188211ade1f9c34b89518b7a08bc4374905909e211c4a889050e9a31c2482c29512ce1d344824cad86f631124b3c499013e10443a68997198a236c6c68ca292a31d34648490586f6310a471c06303d2213c14a828d08224a5c42a89511aaa238c4828967195a36546d2c37b1821365614685990c160dec3fd87ff0fc61f5484c8c0f0916212c1e485ba995b1afc04f84110a1a32b26bac48b0b1932b624c8d7495a304848cb496792ce0dec60d4967882235ac4b1c37b0c16166461d49059aaa1d344b1890506f63062482c4111ad62414915874d0be232b24b1c37b1895238e14a8d5515a24a5c4b1896711c60dec60648e38d7e238c146841106f6307460f85091b1f16649204d5595a20c246aa8885003a10b24b3c9671aaa0dec61349638e9a258c6aa8d8b86f630924a8c06303d20a545688855109e362c6c789511aaa263a6c7d297013e104424c8d8f0af2122c20f884b0b1a) (ReplayFast.packedGroup 6 0x41a6622837d16a14186606837d1621417e3e887c10585413e02781b4a09b12742a49102a09718e44a64d8f8faa363a822c2f30cf9248682286cb0cae248437c5045980a25ac60050418fae202a4c3c80d10161fe485586f90d26261a81ec0b50ad940ee31c86cb0df140c614686069e3f3c7c96491329df705f477d4711862e1c44093502b82424c9a7c5c2170e1e1e2414845358a5e3e2c29a5029a14a2d6a7e2c3610c9205449c181891f89409e31c867aa04b19642b350238d6e169c931502189324c5a80fd23d0dc9406e74c8b7aa02336dc6d4cda916d91dfe3bf8390a013367425d401786ea0ddc00b83291f41401e3608bb8a00b320424c8c60a007400c5d285071715400e289850d17013ffe05b85a49ff3167c31b8854802f020400b8f9680cb01940a88ff19eea0dca7f7c01b045a0a740634fe79fce141c289804914313f9e27a8fe69f433e847c04fe78a0231827eac3811ef53f3e0408f9691ab02041ba48a991520df446a4fcba7063f160c28fc182b20d3a7dec4fd17313d663698705222a11d42b380b71eb102fe8d18549017d3ed618f8139049e0cf27d7c9e116ca3ebc24e91029f1705f47c54fb18b3e18dc3034faf8a922e527d4c46d0ad93e8e2a6854917353e8605e82a29f3f13f47cdc50513b53e66573837d16f13e5e1ba837701063dd27c5c54709b13e1e040808306ed3e0e05680b7041e4c727c0cf7500563dfe0c483749efb4e0c0c493831e8a06140ac4f7ba3462caa7bac329065600aa7b9c08100fe06d27abc37706ea020c3558f5689b313643824f678a4a13227aec1b1036a03841074f5b85ca0a8a7acc1d70b493d5e88583771e9f0bb43814f45864a1b6c74783589e77159c79cc4750e053cde1b985eb0d653cd631c91e49e670e0459b4f2d9a4a44a2741c59f0c8a261a34ac6950c0e14c41468e829e5707fc1d54f2987022ca2791c32526d13c8696591929e3f18fc33d46298c524a5a2d2c0c12215154e146837684b718e43659193215e2084413881f071a0e3c3fc871b21561824302867d0cf6154c2d280dd04b53c1e1c0837b16053c160be85349e031b5c1928efd86e60dd40a8818503124da277dc1db03613be614686489def00ac19481ae9deb0fac4024ef38fa21f248814ef182a63bbe1b68f4a9ddb1f243e84edb87023b6a423c84719353b7635f86c518113b6e5a6919b16a13b5e02580a0959b2b341bf8c429b0b0dec6c24d8b95a2362c5354ed58716462a769c1ab06ed2dee74f8b7a9ceb1b742d986b295c739d45714e95870a29c2747c15106e5365604d83db08952dd61c08b06913b144c2bc85bc80c74f5c03148079b2a2c1a3e5c6af06e519d61688a6e8af342d437145758d72247a299c4a509bf015402884ce88c71f444c9853280c715d40318b8716ea3702031c5f900c50f1e1c08b1e80c717d403185750f9615e444e8e270c56201c1e3846f0cea0bb44b343c78f9618ac44e88070aea43ac2088d5508c610b437983c70d4a1a7c1b981510bd2137a712c2a306e535563158e24913b18ac44e83090c5635522bcc62b00c6201c2ba87cb08222e2c5c68b8316ea15e456d8b810a263aca713c3811639137e1c08b1f09be2c5a6eec62d2495018e2ba8e271bba18ac1c0806315fd37761bd8e2689bf1afc26f8ddc9c674b7c9ae43a389fa0e8a713c57516da2dd46d4c37d15b536566ee9147130936061bd8d5f9c662b92403c7cb100d32b61e78a5fa6be4cdc3f64a499492297a403cb75100d29261bd838314912b0e1c18d94900f1c1c64d846f0cb63a3c21645758f9615d45ba8807085a00a4561865b0546326a561c5750c562b0a403c5750c56201a52fcd8114bd2dd631580628aeb18ac2ba4ad18702266e1c18a5491830dec580487f96ea0df457145758e9a15d443f88c10f96122c65680631d8e389c24586bf1abe2b444cd84dd1b51266e245899b1abf29ac57284dd1c6532b65df8acf09ba32b2460c87f0f96018c2088ea51d8e357c4608e95194523064608ecc9abf357c7634ecd87022cca763cb2707022e52752cbbf1d3b0e045a84e9591823a2e1c08b4e9abf2ef44608ba0917f0f3c25b487f8bf221fa2bcc48b09ba15e243fc5f50f9622fc245857500c6357c2c8858d09e23a2c43f8df304063a6243fc4110d7e44a441087e706f63a5410185f11d3a2b4443f8a029d3b4d7c60f4e958af22922745ce951d153a661bd8ea49d2b080c74c4e8b8702296a6afc063117e15d43e58411091616442c684f11abe29bc7458ae89abf3a5474e912910421bcc3e786a51abd3a7656e8a6304060df45b74e9595d629c41018e949d170df41018b7a9c170e04526487f8b3e12643e787f9102e48a4745887e9b1f20f44c24d759d3a2dc24c2c6450d8e1be245fd2970f9610440318e0b117e26146c78eab09323b1c1c08d749d8f16643e987d50fea48ac1c0828d0c922bec18a86cb0d393aae1c08b2a9b1f0e045a0498588221afc7558ec7093226141c084f70b32363c5798ecb862a2102763cebb1d830e045904ebb8a123ade35f8eb59c721b9a755cdeb11820e045974deb87022c8a6c6c2691b1922fe70584111d562ebc5cc8ba5117e166424c8901051a1f443248b690d9637ac3f94eab88223aac75a898515be143475949858932166435f89010fa21f4c3f987f5062626149154eb5971e))) (q (q (ReplayFast.packedGroup 6 0x22fe88187c5103d12ce606928f02f23df4955817d096521463688153244912ce18f84b3241e48c445f912510a122fe8928bc8896745cc362850910661b9c08a8821067a1f9c3df822f096622fa8b9d24b259a45cc24c850b06fa3dec3e886d102a615243e484e8a497309450485490932142c776c6d11dd948f6612923d141148c65ea91ab86fa2bea419c509106545ce1be89d08093315c50c8049246130367be928f02f24aac0be8c0d25aa3c048d58517217620a43f0837d22e62c42907c5090a1627da8d5cbc706fa2bba7acc37d13993c064fd837d13853bb60a98b4a9d1f3cac0634b4b9dda14c22e9c18b094a0dd42a288db251105e62e9817924d22cbc7608b4b1d1d3b061c08b9c9d1f05e493485d310db2cbc1be8c2890174cec40545d382f2174c599886d07022e82436c31f10da174c0bc906e9c4b0e045d14c2d864a3a3c2074c1d879e143c52f49ff86fa2c822e9c1010ba63d6473d81792522307461685991c4a27fc56f8ba31d82154431c82ad2356483a4ffc38115e627fc59a4ec18aa2483c41b87e70be624545cf4e259d822e3a616cb3907022e9a60ecb4b0ba705e42e98d7493ff1b2424e85511c49174e18f924b25220c7c46a85d3020205e44ff8f01255630740be8b3916422c4c5798b350c72253424c8551232130760bc81010ba60c7c46a929106fa27fe6188c1d181e27fc61684990d92154431c86f9106e1efc3e793210a62169608a817d0b49480e1fb84ea8ba7480c2e94f0786d61bba6bacf071ae9483e5af8ba720762e8a080c18b1eae04028d5d147254144364ff837d138d3e662f98c8e9f070c5436887f29de3116c777c7b3082d389618a8f829bd737ac5c84bc38d6248da4b8cb4307022ec2497d22d02b60cac1ba4179a53224bc5e1920f0aca05e44b88ea50a9639ec7128eef07022bdc77889cc9ddf152c5b28faf13c21f2427f81530fbe3dac2be81db0dda0ea24b8d299125e2f0c907856502f225c473d8e251ddd3e0e989903a9ddf4a442a58e7b1dde0e041b685f301764c5457c933f139d3ca657c89cf221a2c6a777c54b06da17cc05d88e920ad3a268bc932c92e34a644978bc3241e15940bc85491cf625c47778e2582b60574012832b190f030471249719d120e045b5815313cd24be907929917863b1c49792911afd24be643854d0c7224bc41d871b12e124be81d892e9aff3ca45cb4c87965a0e045cd4bc382f22d2e18f886d86d24aac19d81a707511b3e43686cf1d4921b65e1838116a91b3e2cc8c8707022d2c57e86cf0c6e0c5443692a0990f2bac5dc863703c635fc950496d92da181a585c37d2355281e08a822f067921461be8af08d2b39a4570447d8a96166431c86950df10aa60be853083c7166433e82a90562214495041798ba605f4948920f253249a40bc92eb0a9a078c61b8c8723461f5441e86571e022fea0f1c17924d24a6490785d302fa4bac0f1837d08f9078e2a681e3183d27f61bd8f988b830f242e0492f8d921be431c8f0117d524969298b78851f0e045b741798ba605f494892991f0605e42a6828f08fa2ca44e791a303da13fc986447d8a9a11f436491a30faa20f432b86f90c723c0457b447d8a9a271459381ed09fe1b2431c892f0af90a3e2a68b0b03c62c020bccf830ba605f494c837d252205e42a68c23140e12748d187d10f92440c7808bd282f315340bc81e38d9212748d187d10faa1f2441e86f90c723c045e89103140905e62a68925184227f449386c909fe166431c86f9106e20f43f387f90fc24a84302857d0af60ab414781e303d611f4968873d0f6205e27c1c5d302fa483c94c8f83165a2c3c4e984ff234615240f6930c9f074a441be8c271416312427f847f017d3d7618f8e308ba70dd4358831f06563e0c194926906ee442c0a882e5017a02cc060820f0366451404d85d3008600ac1ea84c90dda0a2a2d2c5a51eb94a966c2837b2542191458352a18b32181a5a3c645168d4a660c5920f0203040493a5289884a3dd293ac18b0a8a49cc2108fff0ad949c621c81b2a4cf0db41d4526391b60f547ba525387022c2a925c1391001491e1be8b14a48311fc9ab8978a2a30ca48a8523f8a0e45861e7849914bd30368b08c0ca47b142c82f5239885a1112918c1530da21274912c54923463bb677684e8a43b11b42b35219983e0df45915215a4524dbc3025213a22a0bb492644bd897a2b049ae520f9eae480e0c58f58a0bf417c9714e6986f639a28f7c18b263538c68f7837b1c6147be7348b72a3db36146af51cf86fa2cf28d9c37b15b946ae7508b6ea33736145bb44bf822a12fa8c1c50719592d169e985bb0b2e2d128bdc37b1d3536c66d88b6ca2e7270c0f6916b8a9215f28b0cbc713f63bce24e8ef2a2bb28041be89c89de7152477991a28b872b042e15151a22a0bb41515145836206cc0258142a27f1b0c7fc513d9f52151289dc54709d144963619232a2430f2489d5113a49a44441514bcb97964ca44ff5111818a0bb487e5105830a11d42b350fd8ace1c1a87ac10f02b543ce146924ca1e34c849e784e8a1d7045486dc35d067542ce31c8f20a11f0df458b508d8d7e142491787d1211340840be92aaa1030f242214c2f966e0df46175077963e0df460d5075984241ce1be8b26a0e32c4c1be8c0ea0df30ac1be8b32a0d70c7c46a8fa12499) (ReplayFast.packedGroup 6 0x282a05fc17924d202fc5a080fb063e2eba07dd26902f202fc6348b41193a019c65c80fb187205546448baf0a9632c44fb8a3717fa142c3e687bd0fb64c9c2be811503b60cf41ba817d20421f5441e924d2076088465a82a305fe0eaa0aac0bf02f249a45a0928f175d03ee1be8b40817f05e407d8b370b4a02fa07dc5a502f203ec033815516ae2ba45a785990fe61ac4352832515f649d459584990fa61f443fd883908fa47fc5a947f382f22d5c91b8b2b06ea05f481087d10f8240ac4e847d3862a1b2c3f9415581f616940338155064a1a9418986b102f230bc1c08179177a2da42cc86cb24ea2e6424c87f30fa21fec41c847d23fe2f020aac0fb0b4a05e403392371c3605e46178f7f0b320554324815107024e0c0c2817d0c920a345cc90210fa61fd43038e050dba3c8a0aac38102f2064c1ba817d02a930be1c08bc49647019c428c6b124e9169607d81790b4a4a3c8028179145a307465145a58b4a21444fbc31f1efe2c8a428c0fb0b4a4a3c18f806702f221444fb8c91147a1f343de8d9c8f9b1f3484449f782f2019c07d85a5251e214418f86bb185e152c1ba817d20421f443ea87c1107a27dc6ced327189f04543ee49f793ee40ec8ff8a40985f05e403380fb0b4a4a3c428831f17da1f74511811511da1ef42a68497266921466628c990932307452147dd86ce0cea2d2c0fb063e23540bc806710a22d5c58689d10a1607b49478b2b0a9615f43ee87bf0f9e4c9c2d2902090a305e494792db06fa05e4612854b255605f41e7923c8d2b0d7487040fb82f22c7407d869502f231840338c79063e3dfc9478c5710a22f94591c64906b605447e548518a961aec6388599249a0a344288639207621b68a3860690a347fc63a469582f24b52033d269001621440338b2f18b63b04934831f0d2a3d5c0c58185249a289c63d91130442438419e835b022a4ca45f84695a4d221b2033c851001649a47ab817d0316061403386951efa1424591912517d12c8e36292331bd51a56284831f249a444c110833d022a36744764067a4d2002c58a806707022e0a033d2690016019c7ab818b189e06140be8851249a444c1108a1121c2145c1ad8bdd0d8a48ca033c851001649a46d88dc10d2a49a4033850915ea429441087cf251e30bc5914dc190a249a40058db11b820df471c4e6b86f62d8271cc38116e537061be926900ce0c7c2848bcd0d8a4a3c60f8c2da45e1f446164db1a48e3042033c6db00cd2146005817924d22d046348851175f0e045d74851a4d205e464e8db11eae05f40c58185249a28dc64491130a16126411090e106b621445fe4db1a4d205e46d4cb4106fa30e2617c31f185b264c8d14bcb863e0cf408a8bca981b2c245808aed0b3212641e84b7f9c72429247dc37d051d237e1c08b9891a71e9c397484f8932213c44fc22f082905ee3f5817a909f142418f833d022a4b1c37448338faa4c62388c2a725411c268ff8c9483c7078c40687e70ff24cb4156c2ad254118f61be8db0896f36dc56d44b386fa0e045b64483909e4a8220ac4b30dd10d0e2a386350e1103ee1c08b8a80cf0d74616400b9efa002c03380fb082a13dc24b834309060e04579448387a21664766434380ce125c7ab818b1efa002c07d841509ee1b0c916817d02f22e845c78b5f0b3214844ed815321523d445a588210a8e205c64d834302a23cba20ac179062f2cdc05fc3811749019e0058b1301f601261c08b808017019c7be8f57030a062c0248415017e0c5c00543d18d8a3b2a18bc5091eae062c0be86c324663b1c24b86c30b323b2c1c08af080173df47ab818b02fa1b0c2849233172a2d742cc84970a12237c47090a510421efc3fc881711da12dc189831701f20f341e8837300160a343db86070c16116c20b441580923df47ab818b02fa05e40c980fb02aa125c1d1c3a30b323a2a1d1c3811ef6105457d4155973223fc47d8bbd16d2141c24b854923461664368885120be2d2c3e883cd07a205543e087f30e2223b2024cf7d1eae062c0be80fb00920e8c6e0859907022c44577849d234610567c187d087472dfc24e85490d8613f48d18b4b0fa205244118f45205103ee0338f57030a062c05fc31f249a444c11090e880933d5c0c5817d02f23df40248be480cf03ec6ba806706f603ec6068067017e3df436183a30a120df456e8ad7214a15244198821105204543e787e123463bec2be43a386f614246af818b27061b0c2cc837d15ae429424b8e6a817f019c07d81791d323a7a033d025181a36a428480fb00ce30bc85a85090d862dbc1d184110c5602fc0be8414817f152405f912120bd105644f91fe80cf1424033838116121b0c419833113fd019e2848ad911a62ddc5bc86c316de125c2a483a313fe1b8c2098415055a08dc11882b11042209c40f87cf0ff21c6c3e2853125421a0c274863d0906019a812cc0d1b5203ec0c593830a12409485ac38116122bb436184970b323b2a812cb770d86166424b86e31cd7208440b8313246d36a607d81791cd530be36d938326b61c0c0c29024981b03ec8084a0786f636a24ffc6e3096742d499640fb82f20c7c94784b3181a30bc07d86c313fe0df48868b330b32465c50390b681f730ac07d92318d86125c907c6e322e72084838c7e70f7e4cb450384b8985f12cc0bc8c2e981b12cc8384bc9a176)) (q (ReplayFast.packedGroup 6 0x23ec27e849d108111f623e83810a262832114cadd09fa08a22e9c00b164621b4991838106f622bc2e9486d80160c7c59193231152174a409c63908fe43e20d0c59900160c9418986b102f203ec0d08afb16561b442a4849d102e1f1c88189d0834305e40058313063e0c942cc86b101f60e040d045b19eae1c14882870283432da43688b990a92127440b87c72206279207dc18b1eae49d2005c0fb00163b340d0859901f648dc0058f7f0b6219249c18f7d051a05440c28f230d7a1b744098b2116722cc42a8864510da1be2409c381001516c62cc838116422bcc24e83d10b4b14144e341a1801603ec0bc8f3282ab16c40d0400b81f605540058ba1166604e419d837d06ce30aa005c97301f616947cd8155246e03ec2d2897300162e3c2a8887b27ae2e8a2d2c9730016055409c86bf067a204c41086e709e21694265481382aa04e419e822f0fce4b441e484cf0b4b129c409415592e6002c35f80fb02aa2e8462e85a5145248dc3e68c7c8b4b03ec837815592e603ec0aa8b810a1a25cc75b800a82ab0554280897282ab16944b98155001516964b9800b0d7e16944ed83388b4b25bc4b9800b0d7e03ec2d2833d13b708bc4ff45a5822a0cdc2d2496f92e6002c91b86bf01f63ad462649598aa2264a2d2c5a506ba0df45e58c0e8b4b271c0a38b128017002c4b980fb0b4a195c7cd45a5801625cc07d806718c61444517400b81f623540bc8959174225bc65285a5001525662cc895912e603ec5e48b930fba2e9c7be849d06e62d7c14689db0d86054c3738821103e1fe43e28607267213a25fec5470e0d1f7609c87dc97272f244b980fb1aea166409c8b9306792f5e1ea84ce979316644b980fb00ce2e9c59c837d186243a45c9c22f02f5256607d88d502f22e4c91b8b8f12b2169609c85a506792e4e07d8067246e320a4b9c0fb02f225cc5d24b4ba31e13a24b9c0fb02f202fc09c833d12e623542d24b2593261b9a510c6bf10863ca2506c49d07a20dec5764a0b8c72078a4c9c8210f9e264c29849d98d861b9c2948821103e1f3c3e291a319963eba4a9c821103e20a43df87c50fc243c24a7c9e3093a2f22231c463270524fe3618c2c917f279c49f849d117d227614687f925410e8e71a8b6c81f703ec1d1837508c705f43ed422995ae152424e90a5103e1f1488189bc82f705ec2de414985aa03748a040fb88c60e8c0a4817901f648dc44e8229113f13f444f48cd86c2224a44fcec70d7e0e042a6887b1652210e3738721861a20a43f088430af908a61d184fd02f205241d1846301f648dc44e8ead02f205241d1846301f648dc44e83751efa06141b986c322220a8c763828d0d7216641c08af107a21b9c24a882104521fe436c92a1164a18dc0068721165122767bf8fbd172a22745cd8fa3119a227c5ae48cd9f462e6c5ca88cd1e6a4f5c5cb48cd9072208c85d89d8913b2e542cc83751efa0dcc5ae828d214a20843f387f9254218d438186a90db22e4c31b85bb172e1c861e4830d099e069c1d540fb874605247bf806701f648dc2b28721119a19249c18151030a3c8c36e8ec709fa0e042a6889d1649233676384fd0b320e04460cb1115e2125c1e8472189fa3dfc7d18b950e42227e324938302a2061479186dd1726227632281188e432e5427e86bf16ba0dd49168721231640ec5cb837302a247fc69583471a11217627e86bf10b9213e9408e751f01118e2318149246e11f647d88c088c7052491b8e9a8747118c294817902923dfc1d18f7d0c924e0c0a8817d030a3c8c36e847d0a96213c44e87d51fa9227641e8381169e26145a4484f8a962ef45db8d8f23450e8e231817902920dd40be884f02fa14a424e83a2909f2da477989e488fb3abc5e2446382f2052491b88df1655052632b80bf01f6052435f850908c6423491b89f708fa28845f590bb10421efc8748367045e0cec08a84b90d2e42da409c245049a41aa3edc4fd2249195e09c833d05020cea2d2c24d048a427429284ca89470914126802a88fb14240aa4463a46e423475d9074829303ec05f9237029227dc23e8c53129e254c50a8be10a96145c85d8821103e20a441187cf21561f84231913123ca15f42bd838d071e115406d92ab0e7a05f43d885310946106223ec149246e02fc07d847d0a2e055223ec9f7141a27ac2a590e906ce08bc1ba833b265a069c3f2926b215640ec50b41558d7e11f20a4d2cf246e02fc07d814902aa1afc4ff822f0d2905260a481558a2e3c020a4c5990d7e41842a581490dc63acc43d90a3104220a420887e70fc216ec2bd862b2241052657f8aef1026195a07dc0bf00ce03ec2d281550fb6213c9c1818502fa19240a885091efe22745968499119a3c8c0a486bd244922764279383030a05f432481510a123dfc1c08b9b093223347918fa302921af45a5484f9d4a14242cc87f3070248fc5cd47f3965a12643e947db82aa019c2d28ea500ce49d424a91828fa72bac1e88afc82ab019c2d280fb017e48dc4fb815519263b7451f87cd989e465a0aac9f70a1216644278bef0d8a055485b45a581f602fc03385a5078e2e322d2cc7313ee286c5f385170d8a11f64ff8155845e43a207dc0bf00ce48dc74b907701f641a483b8509113e1a5207dd0690a124b5c07d837d16fe2bf207dc59917ae1b1407d822f113903ee19e8115232e) (q (ReplayFast.packedGroup 6 0x219e63a8a1917ca18e40a986f890a348dc5958c950c72237c91b8c57092e002c10189f714462fb40a986f90a8e148c2c746f98d922d2c37c47218e4231e2421c4970da2054c77684e902fa1f1c0d887bf2681200697288010c564a1480d4801a5ba48dc96c92e70c721b243e647f38d96154424e8153169640ea384c6390d92154437c8987106e3a2433e87f90e210da67bf8709100239ec3f9817d06d2219c4288be110862852433cc73181228fc24c86d1079e054c94d87c709d60fac2f98cbc86d31c24400929106d1216e2b784870b251fce0058203255645121b4c36922c239ec1ba817d0fe62f8c50b88438aa20f1e24e8eec86d3458400583c706d22e32400c70910024b3c24c837502fa210c83448518932210e2a88833879e216c29848018e124584948880121451f362a887cd0df205f441b889d06f120061ba817d20ee1fce31c87cd8d92154424e91910df11c269488709246e002c3e68ec706d3080c1b4833904fa0eb23eec0b50add1f363ee8b11092e1f323eec7dd0fe6125c6bf8369067612f608a83cf09791fce0f18a0b1f311f7662a81e30be63142390c49719591c2691b92910e4241cc91b870925221c8424b837d0f9b30744e24721984e308c6108a0b16011c2691b90608cb71ad436983168c0706141ba45ff8b4a02fc4334229891608a42ae80c7012a4db22d8c65b0e0512462ae87068453124438040fb8016235407d82290b62080c7ab83ab030a0dcc17282a3003617ae05f84dd0aba11f22d8c6d31d3116961b982ed0e0d08a691b800b1efe23542f580fb0b4a3a6207dd23700163dfc46a822901f617fc2d885eb84063d5c38283ab030a0dcc381855d02a20b942f582a3003600a41108fef017e12bc2168095062e1bc422345ff8d3e1b4c36c91ff177a2ba45db81e3178116c611480fb16f6169691b800b1efe235435a851481f7002c07d855384060d9c1d440fb8d7647fc2d286d30db2127407d8997119e26740f1898881f70dd40c2817d0db21b4c00586bb23fe23542a98b1d169e2d4c5a485990c6e297c90a83c9082203ec1b9828d05da4a8438388330ffd154e36c86d30d7647fc1be8553188d169600586bb11aa3dfc91b85148aa7310c0f18c3e82f300040bc4229a46e002c7bf88d504522e6435a86d30a2908a691b800b1efe235435d82290a2b0dd400e83179e6e1c0a114c6d30db232443848b2b191a078e31b81e282f31aec3598185246e23540059213100202fc35d8135034e16442ae8d7123ea03ea00ec1850d5212bc00e83bd078a03ec080cf4f06e503ee05f8445035202542c8855d018d02fe2468487018d019e35892628017002c93480bf165e03ec0059269017e2cbc7609269001602fc0338b2f06fa1f746144067801649a405f8b2f00ce03ee18f8ec080cf002c05f9269165e3b0400580bf24d2316c0808c7b02f232740338c9f0d7e2cbc1be8c290f9a289a05fd269001602fc59e80fb001649a405f8229167a0c7c3ee92ee845349a40bc800b017e32c40338cb318ca2cf41149269001602fc59e928f01f508a6642908d01f70e045d540bfa4d208a418f86ab06261ac405f800b01f616c42898deb12e21afc2a686e7093a208440f87cf0ff2205c85590990c0617fc4b64229845249a491b80bf001613f449f8dea845308a43ee8229017e002c9349237062e27dc9c1817d0fb637aa18bc00b24d248dc05f806709fa0c5c4b8854d1bd6145435f8b83092e2c9228ac6bf07021b9c58a849713250c5e03392370aca49a400580bf09fa05e428a8521125e154c2a68f6b0b4a448c41c8823062e42ec8468a108b4b0d1c92681511ff9154e3628c6b191628e42a4849d12a642a2114c00b24d23d74114452b8272436a114d237017e002c934837502fa08a228acbdd17d242345ff431797d242ec50f42298fb6486205fd269001605e45a080bf175d068693184ce817f002c0bc9269063e02fc09c833b16820df41b38c388017002c18f81a104523b345d0422983420c5c114851507021692114c5150fe60c5c2a981a100160c941148381117a2bcc5908b3904b64f5c59a425b8b320f4443d852b04b508a628a8229062d14563f98514862f05e40d0800b063e0c5a2a9c721017e019c0d0800b064a0c4c2a9859907022c4c5798b2116721b1424c88171042464a114c1a100160c94358818b0a8a10441c08af30d8a08a2390c0670a2b0684005831f0d4a2b7c5d38a0b23fe38920d0c17903421c84289851514791c8600581a11086214445f83250fe63b746c28381164e2d442a586e70e423b6a45fc6b101f5214642181a102f23a2a421c1a100160c7c0bc8bbd10860c7c4ec8b949087002c42887f380161aac2d8818b1ead154e591800a88fb0c2c06342298dce20843fc8553245506860d0800b064a0c7c35586b1045203ec2d8847d0fe60e0442185130b32227c2a5887b115e4f5c57c48af893a0f4244fc49d0fa5210e44f8b2c8fe711f400586ab04521ac407d85b103421664192831f070213f446085d30a9621ec51045d38fe62c7a23ec00b063e1ac411480fb0d5616c47d1832503421b0c0bc88af09f611f443d88430ba522be7d186c31f7a2e6c43d8843172d21b624c88408ba7253c5b3447d917e2daa114c2290ba606842cc800b064a0c7c23e422980160c7c19281a10ba608a436185990626) (ReplayFast.packedGroup 6 0x69c1ba40178cae005c00d86b900161d3411586b106520cac26584c911b60f5497c843b044a16342c98843034e15142b7422b8cae4d84005801b0e9a195c00b837501f6151c0c58185074615bc062848708ea11c42c98373034e0a340a882a30996134411584950792258449a8d5f127e248441b87e7168924fe6048cbd062a4f2249ad35d09061f943ec86cf1d2e0e0495246cf91d21b3a492c013002a0f6c04d82a3036e03148c0923891930c4414548c185ca0a2a45fc4110c1522de358932325121512427c8d5109d21b626381a7035616448ab8444802f195c005801b0d721bcc2a986b10996132446d83d50876005c0d385928aa7002c46a860306e6154c14e82ed0e061aa426488db07aa3e822a9c55310d903ee07d81a70b1d22d60008066915324d41be88c890db02fc2c685930aba497a3e6c3b707e1195e1d1801b0016146c80d45eb8ba64a84208828d1da611122e9c5990c0906863588f730341169630185a5017e16421d1c01b04b70c7c32b40fb89a202f621d858c803702f47e2825b01f60e8c00d8b191dba1c8200dc0fb04b60e8c58c80bd1eae05f40c5801b0d561c142a38ec7093214c44d087d08037002c10183ab1eae06141b982e50546006c99585ea89bb3d6c1b9439b8aa2137212dc39b0d4a47fc00580bd07361a943798325063e1aac18986b10b32080c07d88df0f9a096c45485d3051e1afc43648a98406458411447cd8b320eac38182f10c6a1ba441088270e3619f43618817092e127462a439b801602f4101919d0735154e00d82a2873702f41d192370016080c07d85531f8a096c1cd9161051d0e6e91b8fc504b62dfc1cd8a0b07022d9a1cdc38116d508a61c08b9704522e6a12dc59907362c4458d88b515b62bbc12d85d287370e041cd8b888aa7002c05e932b040603ec301837307560a340a882e505461ba4115822110421fe495086350e0e15741858fee8747051c05e428f96522cb4114c5a10a29051e2a9800a817b051c18f91ed0452051c192831f062603ec14780bd06f616641be8add15ae12641d140bd828e03ec37080bc8f7b2dac4f385b182a63d22147c229028e0c9418f831301f61b8405e828e8ab72de443d8b7c851f1ef41478499070216645ac83a38d8a2102114c8bf028f051c114883323d908a6114814701f6156c1d185b1001620cc91b91b309163a5c35f86e70c56126441089930f7e151c1618063210116c61be83a38ab648dc3e680fb028e08a44198e970d7e1b9c1c083a31041156e0a38833202108a60a380fb1066156c8f688b71066180c91b88d50b3216c4454837d141a08a400548a98b320df44608adc8b6322dc91b85b10f7b303456c45b18c0648dc46a800b070208a645482288ab7051c41987bd246e051c07d88330b3216c4588855b15b522de36d8efc8b63051c419863c845347fc315869f0b6208a2419c6bb23fd1ef66db8b868737282c5c64147a46e051c1cd8a071b020dec1be916115b9156e24e83d11efa2bba1cdc0fb246e051c1cd919b0f9a0e048b08b6e87372db460a8aff046a10520afc9fd1249051e07d923702be156c0a3436989460ce20a3c369073622dc1b4839b0f7a2d545948b7f15f2273c87581468f7b0df41b4439b87360df46838b5087370df48b0839b16590da61b48c491d6e31021b4c3691a0e31121b4c7bd161e2c0435f83688f7b282c8b08c268ab7156c0af87bd106522de1be8b4c8f7b3df41be87bd15ed20ce2ad8f7d02be2f443dec6c50e433334371469d8d8a17fe1e78e328ab748c40af43698932483a0afd2cf02be0da228ac639259644a21b4c36916362bfc58f839b8c72217c1cd8f2086d30df460b8a0b1835057e35d815f06d1137624e910086d33df400588d50dc22c4457786c5214a270c40f87c515de22dc301849d02a613a42a385fe82bf0da40f1815f0db20df4609436986fa305a0afc00b11aa3dfc28a40fb81f60da4192831f0d561a9418986b10016057c10186f30ab6389c41988df1d16002c10185990e421b24755849d0e2e1a743de87d5097204540db81b1087e05f498c84dc91bf062c93885449067002c4678f570e0a151c0be8eab093a20ca2adcb8b177a2da42cc88de82bf0c7c80d40bd864a0c7c19586b10016064c0c592730a8a156c042842502be442c05e8f7506de4514016809b0b0e162474990511e923dbc3a8889da38e4802403c00f02863dca1b4c00b100e0da418f91ec86d3002c1b488078406499a1b4c6a5001647fc192831f062622fc49f836922c2166447d838115e21f345948b2d092e22721b4c5990d4a1d3418f832b0d561ac40c592730a8a151c20892f9087206d40d98587256a1bbc2f9828506d2253c74b837b100d253e7008aeb0d924d621b4c3cf06d124fe0058325063e0c4c35888cf22c2166458588df15e123ee2cc8b5d11bf125c368914b26bd233e2ac9272917f0c7c808489d9f0618e441c894c9103127438b48678c6e220239cc73909092146146848290031f9c4bc47cda2c22c021b4d0ed1f8503ee07d800b06d2200410192370f9a122c2c888430ade11d4005848b1aa9210e0c28ffe8f9b200491b800b04061f346388b4f198a32442a88381177a27dc51e8843180d1f36400872110a2127436488670f9a18e45a983811781219e2a886c90016080c4fb88670f9a18e452088431815)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41e08381090d650b86193835085b7024c0d9425b8dca464c803422585b6479207fc6b724d903ee07d8c188037005c27880ff003505e631c90f881ff002c101858f1086164c24380ff02f107ee1d58285075105e62b7818b246e06cc35291dc803b0f24970401b802e140400b84f1003600749b0901a803b007400d83250a55007600b8501002e006c00e901b09e24d8200ec50109e2262c0d084f11316007207dc4f91411006e00b84f10016006c315848b23fe164c2c686a5246e0dd40d4844722fe107c86e40678a32275a00dc01b0a02005a032c01f100d006e0bc901b0036005c03280fb00ce140c4e6406789e200040fd82250d62236c26483d51f9e019a112c00b0e9a096c1ba81850cae08ac26885f307920dcc5a3885083f7140c4e940fb80ca05e400b84f5096d019600d8179002e07ec8f684f100161d3412d80650d620ca419588db09920f5421d82250b1a210c2b7406589e2002c3a6825b11aa0dd40c280fb0cae15bc115847508e2132c26884950d521ab425383c907b60dcc032828d0bd2120c1c086ce84b7129442d8435099107ee0bc801709ea18f200dc01b002e13c400084f503f6154c35884c900ce140c42941fb8a06270a00dc1792036005c278801b03f613d496741fb8002154c35884c91152019a00dc01709e2002c0bc874d03f612cc00d86b106264544467838111f6126412d8593087e12f40db425b8932166488a8377193618d40be81a90a8e01cc90a853108221f4422287e31a0907ee27885530d620ca446d84c907020f540008f810a06215a00dc6b50036196a0bcc01704b605e40fd429d8a1e290a0fdc4f1053a002c0fd8487063e4a3c1ba858f030a15ba14ec31f04560cec1b5828f89ea140c50c4179802e13c40bc86d31e0d05e612d8179002d07ee0058593063e002c0fd822b06ea0cf40c58229018a15bc2c64229a49249320bcc17903432c7427c89d082f3096c00b801d0d760c7c00d86d302f20dd200ed2d309f20df4504401ba46e3dfc46a800b003a0dd200bc00b002e080c9b5800b0036005c10186b90de60a748ff81a1074608a407f828f1d8e3b74371881f0f8a3a741c08af707362732147c59905c21afc85b8235051e1ef42cc88ae85c33ab41c0889e845347fc00586c301fe1b8c40f87c504521b0c5b28ec7177e0e6c4f04229840608a41478aeb06362b9a114c6c31c661b8c414875b103e1f14101822905c2282c4f1839b16cd0b865b589e7093a054c27484eb0a8e0fec70f82e102ed03fe005800101fe1aac2f5429d894a237a0d0c01b002e0a740d0455b9eaa36ac1ff8f52853b002c101936b00160a7428d86b923fe00042d286ab109e17ac745855b1d5517ae005932b04063d5c3828703030a0eac2ae847d85d211f22d2c00b053a146c000923701fe3a2c28d8eab0a361ae48ff855b87022d5c5a98afb0fe627420d0c01b002e0e8c35c800b23fe0a7428d81a1177a2ba45e083251efa48dc5e2870917310a7600586b90de6080c2c9843b087e210c26481b30d6212942a9865683431ae48ff800b0a362ef447e89e516d21664368815303420c4c355884f1732127440b87c709d20e6c2a38705178906865e088fd15d22ef40059237173203fc3848bc481ff4cac10186030b4a0eac1b9855d061646f200bc3a30036005c37080ff0d620ca419281a10996132409b836f04ae0a747dd8235116a0dec459429d874603fc194801b0d620684265813704ae005c370832506de13247dd88b5010601fc456900b055e3a4a0d0c01b0d7247fc00b801b01fe0c940d08001109e36141bd829d1d4106862f5801b01fe005c1d18325106a207c8558821000224bc18981a1098e213c3e986c30b32205c2ad849d172e2e6c8258b5c909f1ac446d818b116d17ae00d800b01fe1aac00b83a3109e00040d087050e06131c2c28635121a1fe42f58d84909f002c35888cf064a24bc35580010d86068437187050e06131c41085850c6a1fe42f587d390da3b1a18bcbd102a6281214ec5990702283207fc01b27ae03fa130c3fb02ed03fe00b83a300360a74130801b002e0a7407f8317246e0e8c8f685990dd205ec41082350fce4d741e484c9092a0f443e98af10f7b2be418dc55110f50c5e14e8553003503fe14e80170746006c07f8261a3da211441087e726ba0f2442784c881ff0e8c8f68599053a235400b86e10746006c0008553106a20843f387f926ba0f2426484d1092a04dc361836f125e427440b87bd1e92084c07f8e830bf6099c7f0834504c20c6c3c0429d862e006c00b83a3053a47b442288210fce4d741e484cf109f1aa477e455b96de156c2a88b7c853b0e8c8f6801700360e8c18b86c30dc620843f3935d0792133c91b8375030a0a744928372853b0dd40c284a700161b0c37188210fce4d741e4932d045e16643fc80010dc20dbc46a909d06e60194146829d0c1602fc2088445012a010c4644317802e006c3708317098604dc35c8001109e17ea18bc3a3062e47b2436c6e106de2eec5b289e116ee2b9436186e3093a054c179881f1e820d5c3e29202862f005c37083a30036002c1b79237026e23542cc831706ea0614436848d219a000405f817b045e0dcc0a888c0862f006c26186b9218a0c5a45fc28d117d005e00d86b923fe005a42dc18b0a89005e1d180172035195e42d80fa8457) (ReplayFast.packedGroup 6 0x1512454c7bf07e9224692691bd074d222e1788682910b04e489645118a22271c28489c28a23145c2888b128dfb18943a646558cf64d0c2dd429f95160a7c32a86fd06ce29941c08633149d1bf637e923b149d1bf61c0898a8cab2a2c11786fd156a195455b85f3157a1afc85b85990c4a2ae232ac885157619542fc8abc910b165c363863f122a1f9c85b880d157a19f41b688a88dfb18c44b94655922a1fac41391928b2b0734229921e87c7221432a861a8293114c0e6814887bb1fbc41d429f95160f8c413871b053e17cc1b68ab70bf22aec31f9348853f2af414f8ab515160f8c37e88210ff216544be85cb0bda0f7455b47d1860202ba1eec3c910421fe440f90ab0b2a47942a387bf112200043c083d707ba2a6c7ba850d05860dcc7418aa91572340c150802a8b2b165435785a906e640c455c46fd8bea2aec31f85ed156d0a7e54583e3104e1c6c4c38abb0fa2293c1c08a6506ce0a7c9a44483885614fa14fcabd0d7e261c55d8a4f070229941b383e3103e42ac41087cf0fce000431a86390c7e2ae455b85af2446187448d90e105420a7c028822f0b7a1a5c44586fd06ce438431a92ab04fa0e9480a894f0cf2120a445c4111122000437b92ab02fa041429b802b08562aa23e8ca8b130e2aec55e83e3103e42ac413871b10421f9c18087d11116265a447c8b50cf9222e31c87f48fa30a9435f888f111608bc2de932d0b2a2ae414d87d10c9218d453c867b23ca1bec4cec67d039a0e3445a4987957a1afc2f88ab70b2e261c11790b6930f0f8c41087e7130e293c18693d7015e2a6c9af8ab8932f02bc55c499386ce0be24c3c381250a29924bec24b12e7093c4c38a4e87c725cc55d86f523262af42f9836d0bee2adc55a85970c7e25f417882870cfa203440787e70fd216ec40283c907c60fec1fb90431c1a11a4861498ba1c229924b9c5f912e525e6186897893131f9c4069348930f0e04532497da3262af44bcc36d074d25ce8c98abc916b037422991408feb16643f587f5116a16f24b7c63907560bc4790496d86120eaa302c97d0c0918f602a863c92c30dd4352837701061bcc31286332215254e14f82950015253e0e7808101de458a49fc0f7037606022b9c6170ae524d62d4861c924b059c79249219fc20d1c81c49198b5e1f4248bc6ab246d23f607a84a109d123ee7a58f931c21237e08d8eb091b718ac42348d58c7e415a464c50911c5230696486e4916f0c4c38b471f862a1c7c1a548b5a54208bc14682c691671ae435984c3067922a617883a6906b1f4414d87ca8fa3189c92a4783813e485a3c0c62f250d1d5606787828e5b18949a94681819a1cb2298c1030d0d0226065808883d3017c0f4452f80b61d52243c1bf244111f63c0872900de000c12f4307860e0bec06342bf857e121c41a8beb0a5e301c4f988a914fe16442c9854709e21b0c24e847d17c248bc3e8853102fa1a0223ec2bf090e20d45f588a914fe164424e859309e2151c2978c0713421f44298817d036204e45b2837b08f922a615f837f070a0e0c5e88af716ca1aec92683ab05761bca340c1b1022a139425c447d97a211f41ba452f890e22a4278851b17c2125c29787c7057e16442a386809153121c15f859290f70eac1838f56890f27cc281887b090e203c3e483030a8e15645f5849d0d0344bc454448791662f4443d86d313e6140c2458c05091a121c23b82bf1232245c38183030c6a157c2c280c70cd230041f9868107d6365c7d248b390f61b4c1818585223121ee4f9848b180a11dc15f8c072152209c38d868305e20eac6038c052152209c38d850317a221ec84d832d15ee0dbc31986f3115f1ae4456c5231a8922a62f98c00913f1b64334870290f730145b286bb213642c457b452f857e1efc3e785910a8e15645f582c30a5e0f241e78411230e2fe2436c55f0b21214e077918885f3091c87042bf857e1c1417c8c070ab22fac24e855d0a8e246448b885317a20ec4410837f0f9e0df453f8af724be14c40be8857852a0dda429c5590aba157c15f8919122e214a17cc5590aba157c15f8919122e0be45e88853840a080c06385bf8e060bb408083770222064217cc55d1232245c1bf8a7f24be0dec9098b64857f0afc5e8869f0de60df43198af6857f1b4c60389f30a0a1b6460086ab057e151c2ac8beb093a264c89942bf840629fc0fe82050db21a7c35586a91232245c38388510de616fc17c853f070a0e0c57b8b6509b20afc0c881050679214632c926090870ba497b447d8d56246448b884310a215742af870308fa4632428cb65070629fa427c2050755210e3558704906b15642c848078a1a144c62e46718182030c338435380fe0214224426d86a609b41ac47f3840649aa3eec75f0e491f4e10181b68f7b06dc0d9810525691d4602981428e1315442a68c808da34e9c6e193ab1b2118f6042863c8d9f1b3c8008e8d055e3eda367c6cf054e0acc74346cf9cfe0aac7d9465b8ada150a32bc03b0ea118f61dc802a8b4b16947628d9b02ce3ae22f5c309059916962a98db302da3c5a2a9c16102c6372a295c0b10fb9061e0c3854089f30b0c61244bd825e00aa25bc321064600aa259cb370a0e2c72241d0530dee40da07dc50101f504c684e802b0262132a20fc09f088d0e8e81c901d073e3e42193c54d0aa2287218dc5491449)) (q (ReplayFast.packedGroup 6 0x264472a845f184239243ab8e41038601e402d82710e864524634827b1c9a1e540038d6d0007000c0a9914c84f71d5c7208c211c92393c4c88e5508be070c138807900b61d0c8a485d104f64dfc7234c699322395422f87571c82070c1388079184239242e88792890f032406b80c71cb2119c2708e5c8723119c2c2856682ff264472a87571c8201e40e180f304e2135c72d84e11cba016c3a1879f0e7a1d7c243839102fe39141cc819323a929c64c88e550eae390403c81c301e609c426b8e5b09c2397402d87430f3e1cf43af91fd23d2064c243839923aa39124c8ca711322179c72449918eae39044c88c57868e3942616c7571c82007c02e80f11ca246ec1a38e4894e3009c1f84991804e0fc48fc84711cba1d5c720844d0396119472c80d704e211ac72b807d00b61d0c8a485cd0bce098c724421b8ec2461410d834704b91e5664085d127c630b23bdc019003e017406480d7018e11a472c4757821604341ba42718eae09c472682d51ca11d5e72482df1ca111f61ff8e5483e70ba48c4405d88fa017472c81f31caa030c2aac40518ad11f66b681f31caa030c05883ed044f005486640d781ae31f20f9c05d03333964055c3ff18f9017663e8e5118a202ac1138e4103a2391406981d51c8601e40ec8e5d0372030c058839f033207d42b884931842392416f805d037219dc34487191cbe29c43c641998156089c72081d11c8a034c0ea8e4300f2076472e8c211c920b7c02e81b90ed21dbc39d847d08ba17344c88e548157089c72081d11c8a034c0ea8e4300f2076472e8c211c920b7c02e81b9018602c42aa87951cbe393c34484930dda15c46488e5508ba02ac3b782851c9a0e7c0cc81f2844f030c05882270aaa1e540b38e5f23b63912113cc211c920d1c16f822718d2391406988030ef63212113c75722923084724834703724fa411380d5190b391c13e8e4c932311644c88e569903035463ec5e11ad931a60e881cf1c82456c72145558aaa1e5672d92c102e607447224555984601642aa8e4503a2073c0e98e411c8639747288e4f18fa0a146348c808aab393c2aa864f84ee39222aac0c31846059c7208e4f0dda034c0dc80591ca20b8c0ea8e4300f202ac3ca87430f3a076472e86f7190a193c2fe8e5d1c8606e406185250a4615c410f85550a5a395c21683b9094e133a648d19f07da148c644c3c1099d32162e685d107e63952640c2e30dee01e40dc80c30e8a1e94270864d24223952611c45f08b6308a63ec0c3016219dc1428e4d0cf2476472c427584ea35b2634c0d51c9909c61388e4e98af467c7294c53889e0ecc20c427584ea393a628ce4d189f0a147274c4d8cf20bda616cc2d1c8d018603080e9018d31260df82d50e75308e6118e5498630f0c85e43bf877e42f2617c1bf1ca130b613f8e4e984b437c72a4c23a1be395a610c2771c9d30760dc815c8bc30a2472745dd8bc21772606cc0d1c460ffc8364c0d87ee0fec71b4c079f22370c0b58f0e97db42945ff451182d605c40b98ea8855f144415782a71cc9144673082ab1e3512ce28884b2969b15ac50d4b2196422d34525812114892d3608d811d15b52c864e189a5024626f254fcb4d1ac929c6230873a94d3012c0a2400f801e0b2a027c04f164126ce1dc83e0920726cc54f812114d115ae4818d0b14e102de2b580b7018d2fae01483e097d304e47b94be5892e13dc25c43538c5e0d4a426c35d22590d4e1ec83528cb718c4426400f801e008432d478781ba1e1a32dc30504ad02de05c80b7010a020432d4bcb9f12059c79f4b9397262f2c6b982a71af12f2e15582af1ba52f263d88416972f020c040929e972735dc6e882b31bd92dfe4c89175088d170624a86970b82133a269c3d909a61e022bcc57926b92df62258447079210449514b7b8056063c7cb45578842155c29f4b798c624a5a1efc083010a47c2106c63107be08325b6c247058d2da68d2864a96bb0ffc68c4b558846186a5a9c5e90bf52d4635a86b90a452d361ff8d5c969714ec8694b479bba002a5a2c3071d1d2cde198888c966b0a6c3244b33a29616ea14fc29f157d2cbe20384091aa12cae169825e964f0a0466b4b25964a353c69e84010512336a592c3f9080e34fc1448cdc96471ad435c8fe696431adc35c909e94df2a940908a6e864f0dec5db431b864e0c6c517477f85be0d1c3bf8262963f167c31b901e9637074c0e784d896330db491d4b1185e21fd2585cdd908023f1a580c0d523612bde32e937a908711d44214af183ae0dd256cc05915b12ba606a80d901ba372256cc05b00be36b2418c39f05aa20c255ed0ef092e443a55bc6390c0d2aa6313829b06ee0dcc357811107ce187a52fc77d230a1dcc3c891b8947f04140848540945302ec33784750e09288623283f28d371a6c27548c191821a0a3bcc7790e6d28769d6817302ce3d22506ca0d02e6059c79e4a0d943a369a492ca0d02e6249250ec1691c0528366ed81691b45282e2c281d9099612a40ac4a07885e14fa4edc9db1b76059c78549fd99f207d24fbcd9f1e16100478449db82e605a46cf49d983b205724ebc07b00f239c23c3c217054e1e1a4e6cfdb068e40d24e3c045028526860ae815b01620044866499788c211542bd49358c4624d2327c4610c9d262e02d805d0695261e021828a92fb18b416349738852) (ReplayFast.packedGroup 6 0x1d5e117888c8e8b0ea4382414f8c46053a3a1c30b07591cf60b381691b051cee0de81f08dff1b642ae86670e010ea61d483a710861c0a37cc38506fe2c0a043c087055e3c641598f30804b0f0c1f640138026009409f4699826a04bc0aa468b80a647d232ac9030caa047409189de8cab284c08d8b848ca318e4950464f8ca64dea326c6d90e09186622c92b88c27189c3a64275a4b6094c13a45e1820a06422edc105039e06422e8c7091951172e34f90b08b6f1b2473b86f90f5620f40b093cc8b53189c14d82ca8b131f9c3cb86990b79094609a82508ad318b412488ca8aab04d494945338ca61c0a297c651123105d637481750eb620a2295c2470d29121e31982cc84a30944949447d804e005409e446b88d604740908a6c88d72a8c08d8b88889b3d1c77281631c1910b663f854d192d107e0eb921c883b0fac2ed4273883a09cc1a7441d83aa042c1398fc087d30c241d34395981a101471543239cda09ce13983a685df165c32a42eb943a301a173c323025e4a5213dc6370cf509d631885ca84e312744ac42658792098e2088782843749cc42d8af11f5107ce313829b0c3d072e39683d5030700ac2db82a10305070e09d85332525060e214920682ff094409d833c82231894319800a815718cc20f400588a6034429681810eca1d8c3db8735082e001404540a7817619cc237861e80c33f9c773405d8c4a488a001c0030305001e2c3821a800701847208e510392000c06485e11ada4fa40308e41000602d42f08d6d02ce391495e84051ca6467c23e400380063954003805d08e205fc72e405d80ba39640018e550bc215546b6400780ba39642f08d6d000e10147294007800639541db80031caa0fb40018e5508d6395c03e83f10b9a001a02ec0031caa070c0558e5700fa0174003c0071ca101760018e550b9a2882003c0a718a2308472482d31902001c02e81110f25070e728846500ba07340df8e5d1c8a47cc864858903e502ae0018c24814f308c72f80031caa00662f192f28007001c02e8019014e000a00cc2710032070c7284019984239240558e5904ca17846b68c5105a6098c3c287a504e2006472f84011cb6001c02e8c2f1c8a056472081cb1cba119c86491cd0cee1bd43264271800e0174001c159000509962e880191cbd000e00185e11ada39040558e5900ba10042708e5b1cba161423390c703e743dc2b640039c8231446108e4905a617846b68c8100b207cc72f85d108be069440e80030f2507ce05580191cb104461a38110838707247208341183906663ce864c82ff072c0308e40829f16a42e5411182b2390200cce4f0c9e313c7268e4f051235b40888e4500c2006472041118226044472d411381de1a2423491d8822317846b68469080e10047298e550bc615a206bc3b702ad0186003805d02b1007e07881f28033200c728400780ba33a400f8019004e1d5c72089911caa001c721811102260184226845f08ba115c2288e5f1cba395c72c853b085a184c35986ff2182053c72280bf05de0ba47248e4d1ca217844018d6c80c3070c724817f1cba264472a87571c82017426b8e5b00c2035c64081991cb239340628585185a0ba417285671cbe392c2e8826527da09ea030c7571c8201840e48e5080c339444c88e550eae39040e18e49068e09d472f806107d609c40e187931c9109d613a81c31c92264472a82710ba21e4c4c88e55038639242e8863502fe39740038e43004e006400f805d00f601f40d28e4b1cae11b429d842d018e14ac30c8a9284eb070c724817f1cba001c72189911caa009c02e80c504ea01ec03e8e4b1cae0bb429d842d1cbe15bc30c85d11526069213ac1c31c921d5c720805b04e21cfc8c282751cbe0bb48a18e4a84eb264472a82710ba2098a0e1c17f1cba070c1758e4b05de397c03d827105ce393464087571c82016c72881c90e8a1edc13d873b0ed21d0c3cf80c500ba09d4722839f0392159c2b785710dea07d40a9839484f7001c72189911caa14a429d841d1cad09d60e182eb1c9601ec13882e71c9a32043ab8e4100b639440e487450f6e0bbc72f80c502fe39740038e431322395426b8e5b0b0e086c8698e570a5210720e1c275132239541ff81c2843711b45a541c382fe39740cc80071c86264472a87571c82016c1388019003e017472c91c108ce39140de84d71cb616142b385290a76395c03e83b517921cf20ccc019003e017406480d7018e119c72c418398423922030c0071c86009c030417f8eae39044c884e11ca9018603d807d1c96395c2378617031e10b2003ce51000e39346108e490eae39041a3817e800f001c72f8c211c921d5c72081c300f2264472a827101e6006400f805d05d21dec0c180c700c203b40788d6d1c8a39640b3845118ae14ba0c1c0071cbe264472a8469033105fe0c18c81184239240bf89911caa1d5c7208019003e01742268451018e396407592bd1ada200c72241839902001c72f8c211c921d5c72081c31322395413880f3004e017406282ed1ca2392c1a3821b14e2060c22e84570a52397472b842d0cca15ba003cc211c921d5c72080071c9a320462b8c68800f001c06289911caa308472487571c82070c079805d05ca392c728834709c2135c3458c691cba396c3be80d70ebe39641f48182800f264472a87571c82006400f805d090e))) (q (q (ReplayFast.packedGroup 6 0x1e92165c633013e0b2a588c71b162219f21adc0010db60d6a60ed1690759303630786f2980f1adc8b3418387aa0f6c0c147cb85361f2c0f941cb8002072c1ed872c97872f0c42d4973831625ca5c3cb8724ad12b608a92928907000425684830055060e0008973031e060a5e5c00123c12f2632e89188b8f09442e3436980020da220fc41f0c35236e382869f0d5214fc46d86f28b8f00042e39273053212b25dfc62f0895073e0e781a7040d2ef61ea84c8897b000409a84bc97770fec7f548678b3e219a3a4c5050e91094e12982cc976718949424ba197420cf25c9cdc31c2215dc7064801879e165c40046cf8272133a043cb930d9e05ac0434bab8c6e41125d0c6b1099d2e56123925c83cb14140f2874897171b0431b8990890f027c2434b878b0e4e5a490c9211e9113a624e84e896ef165c1f585bb118a201249dcdfb1276380a5b2cda107f63c4a460c4771181210624b884085b707fc16d4b5380a6413a5a6c62724f64a0a561cac31cce2b825a5c4a5214d2c7e52b838315cd1d167c38744960709bc5a94ae593b20c0a31dc63b08f619ea560c11d17c92afe56f850915b521860408860931f3e8c4c78b8e895b12b4255802a94e31c0c2b74a6f88a21154227907c94d71b9441087f913220a9c3034a1d8d822c7a421c7e71229145e28b84fe8fbb210c3ee806e93c30a6c8e543e581060f924ebc0b10186124a4c7c551174d25f62a88c9e927f4294856894c8f3b11ac4db812313c501be01880d302da01ba3cac0f109250ea63ce879486b74d6c1ad83a8926b0a6c49a490d8d62129c25484a324b901ae223806b0885240e2ac870480bb10a402e45e9804a17a247ec4fb093a15248a748f78a124c9247ac65d244523ce55f8509154d15ae0b48d86849315ac5a68aa702362e3202ac0552141090e1218249005523c64788a6f023a046c5c548f1943226e409189e491ab0f2426747098e1232620c0d1670301232e0e9920887c718841f1401b8b72006a00bc5b9002d226622b93da908b0c244be457388de15ca421c195127d08f6370823c8bd718b42f545db834e176a405c07713ad1f7e36188548f37033c8b2439b8d920e6a2a9c1650aa50a3e280828e8c87158c6fb4583876e32222bed0df2416111a20fc53b083d13660289126872b0e54606840107fa0fe47104395872a136420384031c51136683284091c390e561ca9066872f4f2c82341eb8a2e226489b41118afa2e1c0888bab03d6202c2738bbc822304443148bba84e70e5c374411190162ef43618903174213f44058bbd0dc620a43f08903174204445bb82730b0607b44f04273920611fc5d0421f85e211dc3414181a162002a088c903174213ec26c8bbb0c862efc0888bbd12062e842a686c90f3504464f0821f172a12740c0836302222d920c0c90303021b54377857d0a3d06064818ba10c862efc364854d030213645dd8bb30176235210fc643177e1b244818ba10a9a06043ef8b6506c644ac28f8273043d1f7e3218bbf0d92240c5d0854d03020d040a98111092a15049168f6b0dda4cfa088c6b512062e843218bbf0a9a440c3e487df0de644dc0888a6a8c87190c5de880b8d6a210a3dbc6b10d521c1429c83748f4b0d843a2474982a605d2321c74909b22eec4818ba10d861e6c2a386430e011d263618903174213f426c8bbb0c6a11fc40546438d3e210a2bec6b910850dc63198371131e3dd227fd195108913664818ba10f4a0c2431681eb12da076c26c8f2b03f213fc2be87df104621143a68bbc89ff240c5d088f311ee151c2a68bbf10a21c1a26cc9030f4a0fa44b6862d174223cc47b8a6b0c86151c2a68bbf09b21c1c0e7885101c213fa321c9030f4a0fa44b681db03d62e842be87df104621145de836316ca27843a48575170d13fe14085ea89cf4d5448641ef892e1b0c28486e71192208440f88290f7e1f143f08be521de13a447e857b007e06f40b0812701b61d2c0f741eb920613ec5d0418193c206045dd81eb25222ef20f5c903174213fc5df90a91052139c3db418192062e840c0879b177906064818ba108fe27845df818103d6232c2b641eb92062e8423f86770162074c0ec90c70c8207ac50e8b648c831bb47c741eb92062e840f692a916ed06064818ba108fe19dc4f084ff0aca14a45df88f111ea29c42b680b10372074c0ec81d70ce2431c7d58f651ee242440f581e7029a0604320864322a929c64818ba108fe232e23a847108ce44744654a1d82a61bb47a34903943a240c5de4a5f8a36132a400c80110e9287636188430d721adc5c38bab09ee1c82421c6f3108618bc319801b1755264696586e48b4f169c3c0495987ee1eaa25fc3c9097d240e48186b5216247b2481c6b506da49e442148cb8be62eca421ca6b070a1bcc3198ae4907b18cc8a9480b9a4a1b8a401c5050b61200656085ba89cb04742728be48f6f4f5c5c347ab8b2e17521cac39520fd1e965728385001629aa3cfc631060234023cec79d197e1914661479d8c7218fc65d47959982331c31b8cc48f272f2c703477b9f2a3d340b38e128ed3085415980cf0072297a3b2c59712d60f74402461f8c7220049ae42ed8c3e186c176867285df202c33d42af8c7e0bba107c4fb09ea140c5074087810e0abc73140ed81da083a3b1c2a104591d7e7bc8f2702ce37821afc35f2419) (ReplayFast.packedGroup 6 0x5fe123831f172e17b425186bb02fe4d444be81550d661b64460890d0af230a45468a0103d631ea486cc2b1522311450281eb8a9a07aa460c6bb063e2e5c123817f12fa4d440aa86b30db21ba440f90ab0a5617b4251837f118215e455a8a7b1daa31ea2bccb97048e0c7c0bf935102aa1aec4be86b30d7a1b842bc83c91ecd230653f8acf1daa2ae245bc497116e41c2251c501081e230435d91ff094617b4486801b167a37b452586c31822125c89c811517434a4c140891a94970df458a89c915ea42943628153127e125c40f8b430f8a381a486c5ed1182294446086bb23fe1fdc584831f0d861b8c4ff8ccb045e2a5c9498d7306ea041448181908b4f0df41bf8a471496429424b917289470c7c5cb85a7121a497409c8bd706ea062425145a78b4e23045848ba114a1169e12785a697431aec8ff87f7063e2e5c36186e30af227fc66583c9045e2a5c5d090e126a21b6437f8d73020204ec0aa8025017e22cc7084b3d967a17b461a4b3d86fa17b459e4aff95fe0e14543440f8dba09a41ae840e9613384c58483851521384e1be837f14a9230635d91ff048e438441e85ed1182380614284869183091c36186e50a0220849498e01118204fc08292aa9c0337b49aa8e00918318cc04e8053059a112c17888c09adb464c3d188268e871b646b645578aae1d0a708c289072935b60aa8d6c994b0914126833719493836265828e9aab070c6aa8d0302a91a2e18f86bb23ea1a2c12692929c0f44ec326469b82a61a6c88d4e0582a628526b9caf10c992dd61b386b10952129c1b4422d851a08b243fcd7316ea21fa700caa306fe305a6fdd08f182537de1bd8b669bdb28d461b8c6721520df44108b3f0f7e091c2569320957f099c55f451782022d1227fd32524fe478c81044db86f607b428b84ff0a8e136c5c84dd997ca30422d1c4ad17c9127e08b879902a6446c1a5821505be097c3be870d0b46127c38b493f8c7224fa6e9c1551aa937460ad91df0952132a55fc299045925f64be8c2e92071b644814a61957e0e14530850914c934565af850916b5322631c8cae923b24741c18d1492fb0a6464447dd8a9a25f22b4c52d0fb9026604c8568831b06346e185430d622bc26e1c18d0a8937060a08a9d1dcd36fe03185429b7b04844fc4a97961e2a5a547cb0714a60df45474b0786fe2c1a6ddc381022136de00b8e30961f0dfc6db4a97952e0e14587485d86fe0df45238a4f071621726dbc37d14b5313e18f90e124920dca190c321189d369e1c18dbe95af0e1456b4da5870226926d1c381148d367e12584868c2b1b647ab85590e0a1c0c0eb86148dcf1b9c410879706f60ccc5e64d85887a1f4a6bfcb1f1b0a35fa114c0c1045136761c18a469b37128c9494d9786fa2bd26c7ce6b179909b6336826c9b1b09a41ac484f820e04fa183c307109d361e61784c89b0b0cb41c08b1e9a1349e46844d8187020e0c0058a529aff0e145364d798ff22ada2d6c1090ea1094e31882528b5716ac2d68d049aef12f44264695849e1a52582ce0f1dce05b47c8448f891e12240634a5194a22c126b9c37b10fd35c631a937a94a30dfc1be8a5098f730ec1bf8ac4960f0e14583497d92fa31ea6b6cc2f0d65357e058903c9aab1ae425286b29a5701142674d2585320b1a682c13b1a09342e2b681d70a89019e2868066960b2a341c28b049a1305047734d07a6b611d49bd41ef8a9a07ba4a8c95117113416099802a8a0b141427b8a109a0336945c14cf993ba0dec5004359864a4e0c33683588cd311d45a246678cd2199c0634ce986c23632666cab507062e72448c38120051d0e18f836706ea063444882050e85332e41087f921e6194265ec31f21d20d9c1268cb986ea246c659c105027d32c631291528fa30f541214787845e1f422cac7870cf5037633d82d501ba16525c3cb8709b532a64ec8f4897d32fa448647a38c722c4232fc65f0cc2031a20fc6530c4214cc3d186ab0d4e107c1ba430f861e445a27ec4fd09fd28a651487028e8b1b643a24ca5985e132a651c185060d327e0ff81f921a600040c58376924b249464f8f7702d63c3264fc9251b7932762af866f0e0d087e10f884a919f12944674c958d7230b2648ca0d1f09322613393848bd31ab435885e8989f004c19e4491861e1242428cf87061a0eac10281fd10a21c0c34f91fe968f3e1c1d58f2b168e07e448b88510e052d1e7c383ab1e5607e442888db21fa1c1c353846707c62d1a248cc4f10a2124246dcf3b0e09211e3db88470a7d0c2e7c382fd86160bf230ac61503220cac79b45598ab2236a1f2c00b1491000600083e490c30004430474580021d1226cc00109b12436000890c84870004121437180020dc213ac00104e9055600081548d33000434c463d800218f200fc001003d2d160008b4496f700045bd4c858002496a05bc001016d0bf600082fc990300047f8430780020c1a429c00110a52246000889090a300044284c7f80023e02098c001026112de00084b6817f000405f44a38002128a63ec0011ee931a60008f9698af000477b41af800206ba628c001244d313e0009108818f0004063402b800200aa617c001213913fe2a484fe985b42c48b3801a929f000404f895f10961e0c4a781b48f4b1b6c3d24c25813e1e0c0da84111e09308e1b290ca98430c0424347a58002)) (q (ReplayFast.packedGroup 6 0x27ec50189d5092e01b21a5c34b1342200a1a5c80302ba477c0e88b0486930dfc52e41ed86f62d8a0afcbe90d9d01b62cf886a807b0dfc1be89a4801b057c0f6803d0d861b8c41387ef06920d2c1b4806d001a03e60a385f517a501b607c806d002e2d8207cc59f0d861b8c41387ef10421fe43f386b923fe03e41ab436982be0d24961434b82be0d2401e8b6306f62f3a1a4c1ed007a1b0c37188270fde20843f386b90dc22fa409c8fb5099e132c1e4852506924d745e683570aea365a1a4c8270fde2fe48ff834a82bf20f40f6803d0d8600341a4836910fe36dc314815e86d31b8c40f87c510421f9c5f481391f6a133c1e4935d140230cc0a9859f07d6215427686350c8a151c3838c3a801b0f1431483a1001a0da441e86c302bf1b8c41387ef02bd0f161d0883d1b6e07b20afc14702bd0e860f6803d0d723ed48ff929c873b0a049494369801a20f40f6803d0d861b8c43f88210fce2fa409c8fb5099e0f249ae92ec801b20f40f6803d23da2fa409c84cf07920d8c7da800d239d0d8e00b9293049e32aa1a9c24b05890d2636186e3103e1f143cc8a05062e30f41f5869b09d613b434b854710aa18d437b8707188907b61b181ed14910cce0a38ae683db07b412783238f020d4c2d584d283db0d8c01e8323066607b41bf83c483db1b84292820b14fa29ec53981ed001a0fac1a48fa4864700f436186e306660da441986c30dc6209c38d87ef10421f9c1ab935d073a0dfc5e7832317a50e76540814714f90da641387ef17f220cc1a5433386c600f41b488330d861b8c41387ef073a0dfc58383330dc6209c38d87ef10421f9c9ae83230fed0e7636186e3104e2a3c1d0839d136d0e863f78146873b167c371881f0f8a20843fc831f07d6054c3ef8e8309da18d45fe8ad286d32c241b1c57506c50b162cf8a1d0c6e2e2c14685d705e20b1412c898686c72de401e929c86af2fec5fb814717f10d2e6008c05057e165c77a8c0886930f241f883c109910cce0a38c36864718dc4ac827a861f18ac18742df898a16b2165c0ef119509d62538bd6843b0b4c3b4421986c60c8a044c02f011107a606085be838f00e40f440338066469a06cc0d9189100160e3800483974c8c0e542179f0e2dea0dac1c90efd05de8da827482eb3e1c64041478d9a219a08fc147045200f437085230be217b408f86e9104205d410c837b182222a450041758dd22084096c37b182a22a4502411f8dd220843fc87e70dc20dbc088811713ba085c40189d90c99045e2cc80f9a6ba047c996403d8be200f2036c37b07022bb201ec5ed022e051c374881f104e1c6c41087cf04521b841b785cd01f20dec36181751cd233e46c7892d186e24ac0a9863b00da00f408a809f251a06d460f922d0312127461287d11e3901b60a9837b12561ba4414875b103e1e64373832f0e92446c38f8177037e0b7c10a806d1039047e1e4822f025903e6374881f0f8a1b0c10e80f9042e2d844ee8b7309b6054c08f8b9c843b1b0c37488290eb6207c3e2879904322eb45b089dd16e6054c3a4839d02ee0e8434d83ff06ad0866374817590421fe43f3859926ba4cb41e4822f025a005a01ec03d0f320c544c5849e825b0b2c45f878281f3045440f87c510421fe43f384b1032616649ae932d2486098c1e48041099e125438b821901f204b43a3870b00b6017c275411f8c9a233c2a384e91721045e2f6814702221ba440f879910421f9c370836f0b9a0dec3618c41062e30d45028bd11266098c18a834b02ea0454198811f0b82087408b4175862a0d2416f82590dd220a43ad88270e3620843cb833302ea05dc1178233037e01a4036881d051611ec44541178dd2207c3cc86c3062e28145e8893312620d241a581170e260b7c20542638796166c2dd4229828e08a40a086e106de148c77385ed153a466437488210fce4d7c42441ed94f207b44d44229828e20f4524421797622d845d6893f16e5051e10b817f028e05fc5cb8217197a0d9c48d831f21c20dd411485e116ea04141b486e10aae08ee2928bbc842f264c0bfc17f09460c7c207800b1612140411d85ed14a2169c36186e31042207c10b8afe8477128c0bf800b081e08ec1e284fd04c617b452844fd93560e144e043c594e60e14576426382fe128c0058b09081e08ec36186e310421f9c996822f252604549ae83c904c6207c3e286e1209a1d240f38a89070f149495642638df22a2a11dc31f172e0df41bf8a47149e269436281ed10ba238c27e8b0f0a8e293436c8d54842f166445b417f8a02091c9498115063e17b415284a3065a1ba441087e70f7e1fe40bf8193172a0f146ec88ed070e4d7499687770792010411d821704c648aa1e2c31f0a5605fc5ca82470dd220843df9293022a17b425183c517ca284462d857917b90f161239293172e05fc18f8699157e12f425186e10a562e5429090e10dd220a43f088210f7e1f9c8ef81150d761b0c5f288c126ba0f145ed89eb03da238c8b585470b8e2f621e2c3c90dd220843df8be5103e42ac4868a0f1daa286c36c86b3078a1e0a486c6e910521d6c0a9874902ee0e8403482851419230662e8be10af228520bfc2470dd220843df9293022a14ac251817f11822f945438c0f178e27ec0f3874891db30ac4768c1491831efc1bf8be5153629d44d6857983da1d220f5cbe51541) (q (ReplayFast.packedGroup 6 0x18848a9423ba1c2091412682630b6a30bc35d831f0d66009c617823b0856370c241856d08ea052a1d1c3a3124227a211dc02703ee0304061823b0daa19cc0a544ed818202c418844e9a45a0dd2272d1a11915136e21392068483159412044d38c6e322225fd13d0a8109061209054897717442a48708867f011c8668045067d11ae2358ea6896f28d41e78a16893f12dc24f83fb080a417225bd05b1c2a0ffc82c42c18582143c28c8aa4834314040d044ad8d760602251cf65256e36ca1ddc3bb0d76052c18f85dc8943380c81783ff2059102e737873d1cf10d9e1b3840a84bf4dfc12f82d320650cf635884a71a0a0cf224fce1707ee386223dc66d069d11ae20483ff1d450de63088378881710b487043a18742378216ec55b05ba102a216c27d074d102e6dc8dac84c712dc13142c58a020b121f0cfe102d63c9a11bc955046d0f2e6f283f91bc50f167fa8fed07ee3fda1d0cfdb07fe3f7a053c0a70c390e5e6ed8fcd07fe3f221b1c05307c10d2e1a58de886af37a47fa83ff1fed0cce80c901707f637e218bc31706650d4e0138015027d0d2e7f683fb1fe90d1605980c104110cce6f38de307ee379218bc317080a0ffc7f4431797763fca17bc031005e000a0fac0d303e90b9e1fc8dac85bb10141fd8f5e85b3011c866813b067d08461cb8211271d0b1627d85031459087610a821d1655090e21d91528483090412142639a0a0cea130d1f325e637fa12ec9d90e0908de11b903e84a304741e78d6b26bd092e21d874c8487329c2a8842c848315242164211a7860fdc704405186720cec0288210846f383c1fd904884530f3c2e18874843f43948e8412d879204b20f6cb6f07062a22007c62d010601fc00782c883cb490c2e9922b05ba3e2a0bfc029060a090c3168d24825b08bc096417786fe35ba0a6c37b1701002628080088293056c368412d843e121a08bc6390a2a217c79a81490cf503e61738251252612fc0bb40998f3a11ac50b408f88fe09ea006c5271a890026047809900122f440068be113e6139453f90a910421efc24b817f18021b0c1d08247013e18cc2438d9305e20c145f98c05057e264431f8c0881330264047817f0d860024371881f0f8a003496780f91eb2125c36186e310521d6c40f87c510421efc560815305b20fac130811506c62b1a07cc17f062e30f41f582d88133023c0a6800d0012023c0bf86c30dc620843f3809901f2045c5848017239d045e37188210f7e281461a8ac1002e2a4207ccc65142a30546368915045e005c9498aa1022a079204cc00d0012023c0bf80f90d861b8c04c882081f31b0c371881f0f8a1e6441387ef18ca28546368e0507d61eac34d84ed0c6a1bdc2a3870718e502661238098811f00243748821022200340964009801a023c07c817f0d861b8c41087bf0012093c31485a3022d053631892848013002407c817f0d861b8c41387ef10421f9c047800d045207b40a6935f1b2d053636186e3103e1f1441387ef10421f9c4f5890912162f745ef8aef13fe166413187df07d608dc11886470bb209743be870d0942053427542298d860d5c2ff811683db091c3df87e70d760c140f6935f13de2b042438a7a83db18b45ee87f50c6a047e8d7869081f3023c00480f90bda17d46fb86e9104e1fbc0a381ec822f2f7c89f8be281f3002437488210fce0034047834526be2d8445489ee81331efc2d1408f81f2023c04c90a510421efc12785a28133023c0bf80992539023e04c80f900124294413871b0fde1b1400686e10a460dbc08b85ed011e0504773879d0caa2eac1a98b20811f002408b85ed0132429441387ef011e21fc1bd837d0665023e00686e10a4600241b781170b72092c7dd82a503261b841b7852306f6027c7498039011e1de41204117801a1b84291836f01f21b1408b8db701321b8408f85fa813320cc07c86c5001a1b84291836f0bea045c04c8db6822f17fc6e04099801a1b84291836f0bea351404c91af109626cc05540f980124294413871b0d8a00343708523022e05fc11480f902a60d2c1408289050a09dc2fd82c521460df47fc8b16858b0cb4152863116da0a344978f251e7a3cbc6d9821505a61d4c06a87710eea45643c8825f143a0bda114c833022f1b1400686e10a460dbc1e283cb022e05041148ee71ff2195208bc00d2022003400486e106de0f1485288270fde1b1408b85ed04960b121e5c6e10a460d2c50b42c592a20dec1628b84822f0034370836f214a20843fc87e7022e0f2a1e2c00d0bea2124370836f07960f1400b43cb8dc2148c1a58a10878b429441087f90fce045c68043a186fa168c00d824f15e90da636c8b62868b0dec5ad40f99426285c5d58a1d1716270c14682f1048e1e3a036c37d13790026361800d0dc620843f38009178e4d7c5e685ed0d861b8c41387ef01f22f3a004c00d0dc21b0c37188210a461f9c004817f06de17b41a589fb26be2802004c00d0d861b8c40f87c5104e1fbc03689fb1406125c2cf800907d617641a282d880db003436186e3103e208403686e10a4620a43ad87c5104e1fbc3df815306960a041b483a1092e0b64256826184c212ea1d0cc13028e305a1b4c5f502a61b8c40f87c510421f9c1b482d907d64d7c619436982a63044609859907d6215427686350c8a151c3838c1a80db1b84291836f0696) (ReplayFast.packedGroup 6 0x9bc5494107932e153c08c403d906600f207cc375190e1782050cdcb1f4a0fec7ce407186420df40aa403d836a00f41b58367029e00240388c47198e302c66183a9197e25342cf88370ff240c4926407180e202847da81f706ce053c004824f007a0dac0da81071982331463c829d06fa2d5c926828d1f624b1407c4107807a0dac05081b500e2093c2aa8b97252604bc642831f0d76493c0c88213020e12f20c8c367007a0dac038824f029e2e5c0fb80a10aaa4a4c0978c85036a493c00483a9041606441278555172e4a4c0978c85063e0d9c00486c70df620ec38d88370ff2093c1b58277208a2d3c1eb8fb1045a12f20c8c38b235502860fb8367029e002401e836b014201c41279293063e064402983d904c5084e14c924c832301c41278323029e0d9c004803d06d607dc109838b0321084e038824f252600f40a7836706d606d418f82850426094c0258262842700241d483751966012c10586c705de11dc5df420b80124ba20fbc367007a01c40a7800906d6310c62581b5187e07dc1b3836b1f6a30641279293025e2e5c2aa8c8514120c7c287820b07923a0c3fd928f0f8213e2105c24f249d07de1b3814f001200f41b58a95070a0d9c0a78009007a0dac62181b5187e167c6258639127a24e45ea831f03ee493441b828d1af106d62f68070829f01c40a7824f25260c7c0da8053063e0f7c1ba810507ae00aa0fbce8310ca25ac3fc838f071a2034447827a836b0a841b941af904229444218a8e82bf16cc55f40c5972e12f42d780c482ab2a541c28b0c80e300f41b580710bf5041e36f83bc80e300f41449373020e01c401e836b06ce0a141409293066a04e41b183bb0a460a3c8ef80090456006c0d78a36820f00f40388107048e3802083c07102be041c1b38009007a0dac1478154835f005c6488cb518720bcc5a04155802e36a2083c107073a00f2083c071007a0cd419b82770b5e1aec5cb8763097a0c440a540c584ce1d8a038c03d05024a4c1b385cd007a0a0413b810706d6031429184c3066a1aec2ee813b02662e5c0aa88b30bca06bc858807083230dfc541407191661af426184c702661aec03881910012477c18b82dd093e0d1c8d581b483231bcc2c284310a7d01c60fb8af100120dd42ed859108ee2a5c3fb8071032106be01e8133066a1d8c0a582c4820f00f414081072525064687c86391599041e1b3803d06d60314142828104ee0cd4083819102764d445cb81550b9a1aec196820b0052084c55f8763035e131462b85dd0bca15c44c0823b06ae0cfc1cb84a122be204421b825f15d207dc3be87850a521ec43dd827f20fe2264845427f94de121433c8e3f07fe421a11dc23b0a06094651e8a410c72290a105c33d0415064609d9351172e055400487631a0a0f5417c4107866a1aec0c88333020e11dc246916704fe42c427483751966073c025825107ce0b02128d3bb081632441598b4f14b22c741288b4084ff28f45208a37148609fc30f43e78a1e0dfc60c432194b20dfc586427f946e0f3c50c4107872a177c2f2884f020e012c2c6837507ce11120c8d1670011031601e836b0bf600f41b580c504fe1aec18f9293008a43341ba8181020a02c40c88cb322a614946af92ad086a4912162cb971a0a366a0d7c03d172e3294949831f26a21aec17c82670855031601e836b0d760a14140827721621aec0d7818125260c8418f916703020ccc1a9852706ea32cc082804b06ea06041b982a30166030406281f709260e54222853d07dd06be35d81810b9a1aec1968b97063e4a4c8a9935122ce04ec29282c508561314220843b035e17742f2833e8857132495686a903ee030c33885e8867f0e5c2508357042a097c3be8773067e00e48e9433f88d6360a199c35306c50be609d8d8684fb0fac05dc503209100f6419827d063e4384122891b007a13a41b382f90456093c3b386bb17660dd46279237030a02cc062833f0bf61d341f9856f0b2230b421d80bb11f61e4c26e8332817702ec50f8a33146a28e451884d312250cce05d877b0dee0ccc65b8b4305e630ea175cb651e2109f601e831f123643849e285f306ce09f4141826f051e148c17543a3831612ac215854485d713a41ba81a705d60e8a241cdb1264a4862188cc0d06e50be6256803c85d3165c2ea88c50b79053e127814e85b30ba4188424d85060e5211dc23b07fa1024717423b9c76100484141cb98ea18e463c40a186fe2b52038ca970aa24b6201ec03d067e01c4241803d067e010c05880b3063e438448d837506e61d9c12281330322072c151403d863e438448d8245049a028401e82630dde1aa448d8b97041500f618f891b21c2093401e80a10a36098a050c31f12364384126826312362e5c870824501420934617820b977a3412050c523063e246c263803d21c22e5c1228d050d7602842c2821123e617941e140a19236131c099831f0ece1aec05082110de6082c0fb84312489082e35d80c122ce313a050c91b172e43841228d05063e1aec1e185e50dbd00f65cb82f909fa0d9c11d820b01420c7c62784e901660b6421282eb007910962fc8524814308ec18f90e11236313c122824d0266341405980c1018a30bc05081f709262ef42638425088913f6870824d090508ee870824d0476120e18f8cb884c704fc0828374807b00f427e423b8476))))) (q (q (q (ReplayFast.packedGroup 6 0x21445c486e5104e057c31985cb26622c42083c0570d8617fa051c5cb0e0a07a42af855d04cd015e02b863322a6015c05180710082041c4a2817f07062ae45508a7f1596142436286e91042209c3df871b033a193436c85470e06232431a81db0b4219f20bfc041020e251487b817f10421efc1c1819d958e2cdc0f541078c6601042e586f3020e1a9436286e50706208456787cf0e0a15641ba8547155a0144154417f900e1ba2092c3831509028e02b811100e318cc033c6f30d4a494202bc0571962362a02bc04100ce01c402b812f1b160e04312838302be293c28486e904e620841e487bf0f9e028c109849911ee14d459b841111ea294a02bc07100ce01040888057148a2bac56d8adf0a121ba4139882107921efc0518add11ee0674129405780e22984020806700e2044409786250dd2208441387bf0f9e1c6c1c281391afe057c43e8a5d10f24a6c36283c90146298c24c88f70a6a104447a8ae30b2e223440b823105620c6434180570f66314a051cf870c86211c87d872d22ce158407286a50d3e040406340718082028c092812f1f0e01c44cd41258702028e0208111266604bc038d1670d3e1a94312837506e60404382870303ae1e8430b80bf040a07dc22180a30755019e020806700e22b44020841f02fd01c6088841f171a2e9c28484e680cf019c568932f008201c40bf4067a65e010408886c300e2019c3908b8c820f0afc60440718916041c03881fd0921041e6e7848b0ca601c4436855d061e0bfc0634041802609b441e81c304da464c41386330f46010441087e7265a08bc179810707062e22083c1c30d7e17fa020c26d0c66454c35f9193103e070c2cc826d104e18cc3d188210fce4cb411782f3150229b418a87170466226c71980410ff2490c15288290fc21f3c3df824f15762a8c28483cd024a041c24d870f1dde0792179c633061221142f587f5052a025c31a8ddd091246bc352896d058721841ba424f8d7e070c1369193104e18cc3d1824f0bfe2a8a127c6330612122c12741c38026070c088838305e5049635f85090932408447b890109fe0b0c38b80f7024a0ecc3b0859d0e1d0bce8c98821038609b408887e7107a2a841e7850d0b761a5c4da900884db004c1cc826d05e60c1c8c988210fce4cb42cc88270e361fe417c8b1e860f070c6c542f3870a0e640e1826d0026464c413871b10421fe43f382f314aa295c2cc932d05f318e48598595156d0bce8c988210fce1afc1c0811114da1664996863914d509b6009826c8387004c0e1426d8b724f5c13642ef88521f2a109ce0b0425070e312915322ce1a9492881c282330f3c08c425f908a097c2f542ed870626ea174c5971de905fe1c0838314b50086010817e85c316d426d42dd894e2ef2162c475193d088e009822285831b6c1ac429d81020dc213fc21307020e0c526412f825e0e0474a412f825e296a136c1c3158509a61fd8d5284cf0c1c063426385362aa464d425f852a25b458d8c510cb203e46ee425395be1f6c56e40af89ee210203fc0af0b5201fc122424f9bba18d43fa42478d7249b2122c29b0f960ddc41a846f1945070e8c9882103864d540af41338dc204ca11ec081010a150a0a7c3250c9205440a7423b85c246a41a7422d851a2872115c38115f1085e18583aa84272b741c28a6284170e0c6d141c38a1a057a0dac3ab21ca2c6c6284139827229920afcda71cf904ee09d83831b4904ee4de8385134d04e61c2838315bd04ce44884b2825f0e0c575411f96d2481208cc50d058503e623484670e0d031621180c6814b199433180c680e318849884051892e127454c404b868a0eaa01ec0c101863272009c1b5081e06d42f9831f002648dc35d81b5007a1b6418f8ba1172e004c34c86b3025e04e405284af1bbe1e0c028804b0015014618f81b50d76031408c90e080971aec18f81b50db2377c18f81b50db204045cb860306ea06ac05f8444802706d42f8803d174201440da86d901f204cc08f8071048e004c1a9813b0096085a038c1b50bda1b6407c8070827718cc90b82cd089610843ca4133920606d207cc31f172e06d40e181331ba501c60da86d90d15014618f8ba100a2004c0da86bb007a1b641a990d70d6616bc9b980f880a3014435d81b5172e0c7c01e8ba1027604cc3a1824502be01c20dac20b036a00f490985f90da62ecc514420b836a1b5c18e836b06a209bc1af41f7817e111a0dac6bb23fe49a42fd41af87d60ba20aad3672749047e028807186ce01c2028c05106ce14ac004803d1792055402883670a560024313803d0d76194c182811e830f158c0c34155a53a2de4028c0510d2a01441b386bb0012188c37940a5877a02920a7c47b06e904d6245851c80a3140409a831d029e06bc0a7805121c208bc09a888506ce0552028c135063a053c02881af8dba09a41a84051826a0c740a7805106720914117884d022a0d9c5cb8d77036a07dc00b9237035e20843df848283ef0e8c11e86e310421efc24187e70b7a245434b87bf097237ea0dac6db04da4e0a0d7d129226632ba028c135063a053c0d7826900a20d520d7c367029e4384117815582aa1b04547419188ea0bb20aac1af0dc504d61b38134829f0d9c1ae813597660022062cb97026a04bc5e58337063e1aec36c865d018a0f0c13b8a92823316d436c865d0786) (ReplayFast.packedGroup 6 0x9ae0c58b4c83b30b6488a41c3825e002a0d4c00114e1029e197832d03860ccc053862d07d225b414085eb066a2b240d4927c82f30a5416440a780262edc0538326820f494414d88350f962aa417086ab06ee11bc38290c30539029e19980a7052a0bec9a540a7997e0ccc05380c3030a0dd417283770d5632844eb829b08fe19bc3818333030a0ddc14d814f04d60b9465083750d62300c66083a91ff6418c1a38f6903b249cc849854b1919029e199810702f232ec313925105361abc0534179820e05e419b8cc1197e32843ac8c8d246e062c35884be866f12041994107866626345a280b5020e172c5144179997e0ccc0a78c03131a10443e58bc3197632340558477017e32840bc8cc101f22d120bcc6cb0a9605e219ac01307062eda199cb4907020cbe0098bb6864f0e0c56442e5a31a0ddc172896086470dec009811086430ecc30c88d301150c7e263875086330d040a986ed063a0c6414490d523be38ac7d2816d1dfd0c7611387cd07e22884013815b09450c663768f60862f1d7490040618a4e018211cc2390ce90c4e0048ef914390c461cb8b0b08120ff46eb430f9ae619c2185c1b7036604144e34307803a0022110c2210026095a131c0c504c507960f2896a85ff13cc2a684970b6d0be60b8920485e71f74272425583a60c0a0b7c5a50a2209542a9816f1b410956288856b1b1100960128c3104a90b766fa901307f6403a165c2cb0e090b467618dc902c63c52113c3f307e202d411342c387d628ea15fc6d70ddd0aa68f992f30e010a5e0a78a4884771b6c11d935a85270c046cf414f86c209cc5bc814e85231b4409d41f78d5207da139c21306c233a4136c8930bf509a6169874084cf0264124863f0ca9099686680351a550956238859084a7159c380420d8d5a0834617424f8a9a093a0a7c6b70de6188c0a7424f8d9226141ee8dae848b15342bd889712d508e61688df28463187c132860484330e0c4dc4213864a086209bc13716a6133a0d7c235035d082e50d8801147507de358835082630b7409883db026e13420a3c49709ea32b2047c147011d07ae28386c707d6153455e41e9a1be15f422441e5a2f24f020e1c327187d051e820814680430084015414b8c4a49dc214814a836b23a4088419d8d1a111a0c8c6a5216105d6741811080a318946ca817500a1060e00e80090c4a454c00e80130dc200241b785010c4a22b437941758c4a0f54213844280af027c4af80570365052e0c8861a8267109c015412f8c4a42e44b9401d80260072044c3c904e5007600e86b9185a00f200ec03d003a0224032c633105648d485886a50c06040438286690e05015e0828750803b16e401e812f011204cc0328633013e0c04437934b045e015c41087e7265a04442c481151dba254c00e894e80af464c37486e50d8a015a032c06503fe07e4319809f060221bc9a58297018e108c3c180ab10a6052c15c4133807a022404f863302e9031612289e081130224097800b00790226370812f0112189401e85b903f643fc03281f903fe031432f85fa818b1894958861b12a60312044c12f007a189487f928b0d4a19dc2fe81930dc20c3409983e30a4e351469c828104ee0a2468e8d2919c6022406a8cf3052602546968953058646720bfc2691ab905d63de886e825f00f4092d279050a4632083c0a5106901460288c7e81532e1c0c583a323de04dc63e8378814718940528b5480af144c5fa403d802600f4004805714922f2405787571239015e01e800900ae02a405140af853616a4170809d02e902a612a86c50dca209c38d8a49105a0a6c17080a90cfa0bc4928829d06ed02a652486350c7e246448e40a381460e0c01e837b14e5028e01e834916b1015e01e800900ae0a6c4b1891e80af00f45244051854205d2020c4a5030643ea01ec013007a20f4028403d8d86010402b803d00a20e042cc86e10dca38cc85b882107920e0c1978817070e12745264041807a014402b85fd00821b840978f5702fa1b0c3728e3310420f243e783870272468c13f403d80a21ae485880a300a21ae402b85fd27ae18542ac8f570d8600f42f08b4b11aa38ca051c041025d014602b80510146041c05780a90c6616640af86c5024a42da0afc38314e902a6152859902be1b1418a86e5216e38cc410881f047208cc1e687f9102e1e6492184990936262c38781e50f121ecc20b80a908b60a44303415f8c6616641c18a790a1205ec092c22f060221bc1d58345036902be08386330146014402b81250d8a057c37280af104e2e2458886370c6a0e4c5c2415f8d8a1b8412f822f265a1fac41390030dc502be31980af0c6a48d438140af8dca20843fc85990c0e0a341b98313015d049631985991a2a1ba4413817b045e0bcc5b38b110c6a18dc1b48702820f015c083815f0b32082c3628315015d041e0af8057020e1a7456b410780ae1a7452e40a380a2015c020812f014625a431982a50b32010409286c50706228c45388f3216e1b9471983d1047208cc4108827079a126424d83010ff21c3c0f28ef10fe9028e0208057171a20fc2ff4051820e15647c380a300a2057a083c051020e01044b4405182fe15647c380a302fe156408380570b320e0428083830dd210546ce805110420cbc362881682ff041c02b804107061a74542410780ae01043618107171a)) (q (ReplayFast.packedGroup 6 0x3f647ef84051bc2148c2f9822680773f647ef84031fc10046022801100a60424264803b01c9011606d8fdb00a63f640088fe10076100c2038fdf1bc2011400981450992129c85e40db80a63f64008808b87f23f82029c0111fc2014c7ed80df0116014c7ed801107fa3f82029c053011a03bc06d920b1fbd03be8668de081b70044065c4091fc1004606d80f300223f6402984c7213e18bc0f440118206023400888191bc203cc740802f019615c400280ef1fbe162c2c28f791fc6070409f8fdd08b20ecc0ab8f6d02e207d40ca81650f6506561cc8fdd0076348420b85290bc23f5c1cf8fd30d1a13b20b8c0050eda0596393920482af065c1904143880a378209fd0df01b5040e69090b081e7023401d8d2121623b5a06dc08d10320e8406d8fd9007610f474084c700a600442c28fe30b163de40028cb3027e10bc7b68a3f1fba065c29689ae81b7023440c93451bc100ee06d8fd9007603bc7ef403b807603c674080e99a42477206dc03b1d0210f406d80b10741036e04680f100763a040d68f7903563db40dd80110ae200140c98fdf01b607c43b784091fc2131c02a80f28077004401d8fd901d2040c0a1803b027a3f620a1c591237e0e82081c0e90326069c7b681030a623c9a081c3171bc2032c39792ba81d300ec07440c99fca0b5c7e9408ba17e3f7a01dc03b019603346f091691ef100ee008808d01163f840648f27103200ec0c98571000a37842028fdf0b16050a064c08b1fc200ec00881930ae20014046810323523f8c40c8de1080a3f7c2c58f79038247da045c3c909e2022c79384071bc203246e881f70991022e01d8193002215c4002808b034e050a045cf6d0076064c44e808a82873de43b5873a81fb19dc34786891fa63f9416b916e8193040c02280c8802303f4008820f1fc104f621d80ac81fb004428f40f38e52034c00291b11f5900460798fe100223f7c046840308123f646f084c504c903ce0088fdf098e3f64077c08d080a20646f04047800a159418d8fe2802300440238fdb0486348426486a90d6230c206fc4011bc1011e00882431fc20fe47ec4011898e1e2c0468d21268e11948e24005808e3de40088de101be011c7bc808d000a3f7c2c580ef041234848ff89d681df011c7bc80051fbe34840774011800a3f7c0238f79011a348400880b5816a03be2c58180816b162c104842513ad00467f080051fbe011c7bc808d0f164334768801102ca02d2076d0cd00220562075c141027a042426440ad9a421bca002c00500863784056800501cf34848be400581ce3f6400280c3233e03bc07380e99fb202c60468034800b03a479380471ef203ac0738fd9016203a47938e81008e3de404680351bc2058c768805301e6081c07681cf0326161c7b68fe301fa00147ee83b918d103ce04680e71fb203a479380351bc2058c76884c701e649e407240f38162011c7bc80e91e4e348404680e71fb200d46f081631da23f5c0e4805b1d0203441048193034e1bcc7b680fd01e63f8c2298005038a3f747e886110576002a079c0d100ee02348df8fdb08a207147e880011fca0b8c8b892ba81e300d46f040eb9fc20f840b28de122d23b42074c0eb01d203be23b83a081d7011c7bc81d102ba19b4298814f21b103a60238f790a623b44740866d1eda066c0e8815901e6039c7ec91bf21be3f8c0028fdc81bf3f841f081710a623b42058c0e71fb211dc0238f79011a348401a8de107420a2c20483b700aa3f8426084c71da2058c79380b101bd039e74080d1011a0fdc2028fdb1bc20a0c86682871f5a00547e982b30eaa055c39b8fe50e2a0b5c62640dfa1c60fc205ac6871e4d011e04680b51bc2011c793816101bd011e336804681bf20647684047816a378406f8ed1011a3db40ca804700863eb474082871fa620c47eb40df816a37840468818816b02d406f837481cb004c0a040df80d2076c336875e8193004c0a140b580d2076c0b68ed10ebe0c948ef40b1821a1a1a056c4051fb10236072801901ca02d47f2808d233e3f62046c0b11fc602347ef8455019210146f080e901be039c7e98e811ef219e405685770e7102c60468fdf08aa039406480b5016246fc86f8fd91fba0fb4202807d004e00546f090cf01d2037c0ac8f791fa63a0479380ad05ae016c0de917081cb02341d08fdb01d23f4c02f808d1fbe11440738f7901be3a0403b80ad064e1cba056c75505063eb2046c0e501d63a046f082c9240a02b47f280eb01de3de40728e8101e23f4c06487250e620ad47688de1005e00649a380530eaa02347d682a5055617241108fd085b33f648df8fda856b1c9439882b50d010b260758de101de3de405882d8815b03ac164934706663f8c0788fd305ae03ac6f0805901ca3a0401780ef1ef20cbc86f8fdd08b6206c7b680ad24090cce16480f11fa60b5c0758de101ca3a04017807701de3de4064846103824d1c8d6832f81d603bc05a80b123f61d7a16cc75f02da0b62056c72301e23f4c0758de100b20394740807701de3de4056832781b23f5a056c0b1016602b422d8fdd0a7602fc87342fb9eda0b963368f268593482c7ed845f01e23f4c16b80eb1bc201640728e81005e01dc0778f79019202c416487fd0e4e46b4037875f05b347ac76842c981de3de40df8fd68463166404f8b7d08ee08c214ec48f088d) (q (ReplayFast.packedGroup 6 0x3445cf8b5f01a62e8c0648ba521962e9c5bb83eb01ae140c0a983c9063a016c7b040d79002001a069c0c90bf22e92068c0c9019717cc5d240c9a4d22e740378d748173002c09c40b59e560eac0e9866681673b943768f0281630fac2818318813b4f043f3880d0fca42ac31f8865055e25ac6cc899c812f33dc883409191e200f454e408d8702274201bc03713a1022e04589b8806f0e0401b408b80260e0c018408386f600de0098031806200da036c63f05d2410433d4035a2ce0442018c031006a2792018c18300da1b84018406d80de01b201ac0350d6a020c85889bc8107020c37e81e30221020e2fc89e280db275459a806c80632794183803113be1b746c6403193ca04442cc83071bfa20843fc808313ce4dec31a8030810727946fe88210ff204442cc83070c8a00c2037c14f003901ae1a6815a80c70fac32a402ba6b60022010c5f5001f18ac4b3800f085218ac93e853b0de61aec031400f8c561bcc041862b0d461a9434f8dc30a7e003c0108446801f1a8c29f8dc30d3e1a94041800f0043122c247810120f5003e351885b0d721aec2a2818f14d2003c8b680830c5619dc294806b088602cc07180e101221a4406b80210bfa0a8401583af0116023404b806f19fa0ffc67d409799c2335466c8cdf19ba01f4227805f01d90236391872b0f4e1c5420d8d350e323522045cccf1a260ffc68840218d722fac151400f8c560084045818d0c524dcc0078305011a0b341638097052a00042478690811b022c31586f30c524dcc007818d12c60a5415e829c81170084315853b24f900860458d03047a14fc35184ab011a0274010408d831a18ac223819d02f2123a045c2ef0026018a040c6390c6608c2039c20503fa227c37f80c680b7477c87a84ce80a7004c5b34049841628e2023c043061500fe9348bad007e2e2427b84e6807f49a45d68c95007d01162469134807f1ae48588d7e807718e47964037a4d2277201ac5f313bd00c677c8606805300a400a825680232a0431f8a7c800f00c40038b1300222c64607403198c200c401b8c5b003a00d201bc00716f22c4a018c031006b0044607403198c2001c5898b35119a31741cc83411286251c62f803118c6464c8598639104e0894857871b01b900c60038b1312920d6c9bd8d070db62e041c18a9b064a0404514830f16890046009814c800f004c0244005807e3f7c01b803507da0f041f980071fb200146f080311ef2004404684071fc2162c24984cf007500fe0038fd9000a050a01ac0071fb200146f0803708ca10147ef4007827a00dc1db80051a421f3401a83ed008a17942ef83db098202e463e86b2800b00140188f79000e479c0218444800b00c47bc808d1a4202d401b920b006e11940188f79000a3c9c0e891fa800b3f847ec8d2105063eb400291dd1d0100160088ed101ea016c0038fdd076600fc0188f7900fa00140238712800b001c7ee83b300223b4425a803f00a60f4c07a80311ef20014119812b008e1d3a029c0311ef21ea4023c71509aa3f8c07e90c8806f00c47bc803703a2014c03986870196043c0ae80470b160e82039cfe100623de401b81d1002205740fb82bf1c19011e11d84bf008d014e0188f7901a200de7ed80311ef20234793803709c2135c7f18fe123ae064c02180311ef2023469080df1d0100de79380071fba3f6c22b80311ef2138426b8fe31fc2074c2c383a107d64324039907b0cee14a437a8113010222647f281990f6900c601880371d02014c0738fd880a700c401b8e811fbe1014045403180a607040088ed1000a00c40748e810a9204a2018c0071fba00c47ec80111da2014c22c80f10766160446984168117010c6f040818d1e1a24064403180623c9c02984e1016100c60038fdd00a611640e0807d00223b4400290bf1bc200c4069808b1eda07548d68081011a0b3c06384691fca0b8c7eb408b9bc2004476880071fba15a4029c08b1d020044768819f01ca014c7ec408b81ca3f640458fe301b610f47ef40e581163f842038de107920fe47ed8fd701163f847f181db00220a1c2688fd3074a47cc1cf85f301f5036e7f0840307fa0b62045cfe30116036c01b80e5074103b638c80d90f19036e7f1808d1a42119c2c291c4806f0044768819f006d02b66858564811711c41f6808d0022022c13a8034811711c42c2849307da47cc2c1803b8bde1472003c0ad1d02001c7bc80111da2067c01b803b0115001e0038e8108663f7c06d8fd90286001c072c0431d01001e04580111da2023469080071eda066c06fc0b5006d001e04580cb1e4e001c7f190df09c23f6a06dc0111da210dc74090df085e00dc0cf8f7923ce0e82065c10b0d0d022e0458e81015b10e4056408ba1be022c7ec842f0195022e0458fda81a302340e880ec8197004476881a3006d02c69058fda80a704f401bcfdf01a200447688037000a014c9e88de080a702c47ef80111da200dc0028fd9080a195c6f087330e96014c141812706623eb2029c0111da203d407b82fa807710cc0298e810e661cd43a5876f01963db41df803a819703340088ed1033e032c00281df0b9d00ee01d81d70a760e4201dcfdb00763f8a065c0050ae216140f881c11fc5014e0088ed108661604740403b89c20b9201ac08d007600d401d80450f9a17cc29140459fbe032c6f0403b8076) (ReplayFast.packedGroup 6 0x1bbc355849d0bf248ec6bf9237165100560248015079201a431f80df002a02bc2fb85f30f9a151c03480490dde1aa42a6855107d602ec5138a1f140e1632057c04900d225ac41c87e90f9202bc31f80150dde1af42f987cd083a0fac12c88050d2e273427740af80d200541e48049015e03840f28011055d03862f980150f9a012489585f704fa27ba057c5f700d200541e48049225618fc05780df93124f02057c0b917e101a600a80490be6432c3e68069015e09f451740af8be600543e6804907d613ec8244069815e17cc00a87cd00d2001c865912b1dce477c82485b1058502be86592790a060bb2034c5f70092432c8958bff0b2e00541e485bb0fca1f5c37786bd07d6176412c87ed0f5a01a4057847701be4252034c049219644ac1f58069081a037e28189f8815f432c8958bff015e08bc11a828b06022bf2057c5f30f9a10b4188406386960f2c20384011fd10056031832d000e1bbc35485f3046e0fc45108027002a11cc48740638dde1aa4003828701be0384057806281c3001c00c83ad22d23b8477383f91dc5037e60e84cc815f012431f85f7050e001c8658383075a02bc8b49279041e3b9a057caa710022b12031cc1d1dd5012691d8063009217cc37e8d8080c7012437785f324f20e0c1c085cb14a5012600985f300921bbc93c85cb15c5012600980af219617cc5dc854d0dde1af437e92910222204c5da40078dde1aac2f990cb022a0cec00380e900922ee45c285f900c649e4057803105fe1bf40da4063800e1bbc3558115067617cc0748049170a17dc5d48147045204443c38ae2809303a400386ef0d56045419d85f30d6a195493c86fd21623602003c049022a17e42fb80070dde1aac19d86a90be6432c1f5806314be495c26680af0aca263c3e684fb2109018e1f58b8d17122e0c05c876500da016c008c54708ee1632003c5f70bf2012400881150dde1a9c35485f321960c5403184cb000e037c63b8c6b011e165c63988fd0296316206fc0b9049e31bc633814b0b2e23f462a4063822a1bbc35484cb24f217dc2fc86ab06761af42f990cb0b96099c54e81af1641012625880df0242018c2f990cb0bee012206fc0630dde1aac08a833b219617dc4008bb080c7018c06f92790dde1aac08a833b0bf217dc0708a6d14ce0f3c5bb4063892e037c93c84b100221bbc355811506761af42f990cb062a048c09085f90bee26c413380630b2e1fc2070c11d0061037e06f80e1024212c42fc85f7145612dc0f540e180221bbc3558115067644ac05784f30a9a00c40a98ca920a9037e37786ab022a0cec31f80df015e0bfc01840df824217dc40080b9144d004607185f92256038407380f1024617cc00880ef0dde1aac08a833b01e617dc06f40f38d7a172c0d78a4681e3038407480e72256057a070c0ef01d217e4071912b24f203845f180b9000d038693c85f901de039c071912b024203844f640ef81d2039c2f9912b17be04844f840e98dde1aa408a84ca81cf1bbc08a86a9099644ac37786ab022a0cec5ad912b0be61bbc355833b16c62004072c5f716c1038e86586ef0d56045419d912b16d61aa42658dbd17cd0386090912b017227d206fcb61024629ea06ec17302d236aa06dcf9d1b8a05ac78840d79e2237140b18ebe81a72bd400e8afa817313ec05c40d1a65a0442065d21b1275032695380c91386032c3f687c310e9032e1e793c10be6272a064d291139e146c2f99361139626fc18a80c90fca4f041e484c90d520dec88c89c081931b342cb87d705d2274c2ac8881138902e623f824480d70434035403f807e2f02040c2030589016e0578ba5010201045d185f5173a233400e4041808202045d280b9003a016c5ce40b98172034a020c0b90222184c02040b9810202e40648213174903260648b9d017201043198d6d174e4dec01885190c6a1ba45888826819317b45cf808100821e7c2fb828d143a2e9205cc0810082035c5ce80b9174a17b43cf822d173d02e606b85f71739020605c8b9f0196034404080db09e22e8c0648b9d01722e7c5b8804102ee1ba4413871b10421f9c5e4811126ba04b420a40db8102036c0648b9d16e202e45cf8041179204440bb80410c920a64472868502622e3c00384991f3e32b206dc0c9173a035e0578183174902be953804081032e9c5b880d1174602e45cf804111ca05dc5bc8b9d010204442d792510536246405781f30d621a94355832b06520b84330863d09b2253a068c04101722e7c297811125222e940688007200638f43148b9c819302e42f68b9e817317345b880c9174e02e45d2825b103e42ac06b8b5f129a18d40208009126a060c5ce40d381a6044206bc5cd017203245d2825b10421fe45d380d3064a05d2069cb350081032606480b981724a445d140c9974a1b0437288210fce02e45d180410c5a21645bc809f173a0c141668183045e0322068c5750081032636d932d0a66044205ccb710082016c5ce80b9022203249af883d000d032605c811100821f943f387d9101a4d3413d841108ee02ac11f40b9808202bc11789150fd6209c6fe92a71749016e5bc80419aea03245d2821301922e941b685f701922e945ce805b0dd600c40688b9f16be147c1f5815300820aa45728f42808303445cf83eb173a034c5d180b911ca2e9c036876508ee01044c7405b8062)))) (q (q (ReplayFast.packedGroup 6 0x1360338a3d24563ec40268a3680eb020c5048037002600c41808383269626e201fc0130062020c504803f01163084046403f8106282401b801300620864101803f12bd01c6131829b193620d4049837703ae0292033c01300620e0403889d080a3000404e404d8bda029a01fc83d0282027c3de402b888206cc0db8105063d0006000802b10420ec2015c013009a00fc123802a807f014401f87cf005601e403e807700f648a403a801300ce0e0c14d8889013e4d2c1428e8480eb0bbc015403f80ea00fc1be80b700fa01e43e79229117600ac1c1812f10ed01d645c8381015d014601f837b015d00ae015800100ea01449214075864600fa015c03f073200ac4bd809116f2231a015c001005601463fd8823076100ae0158075034a01fc02885ed130501fe03f926912fd01fe000802b00ea069403f86930dca20843e785ed00f201f44c180210e3a257203fc07d00f6182a03ac07d00f601fa015c0750d6e00ac0d280b910421fe4000803f00f602141be8a1d09c61bca042c62900fa01ec4ca807f8b3e182a03ac02b034a02e441087f9000200fc1cc800900fa01ec4bd859f1ae21832015c0b9104200fc009807f000200fc1cc80092706000401f839900120c9481184950f9e004c03c807d0056151c29c8537013500ae000803f073200aa026c097007f000401f86e50d86000201fc03f009a01d4044802110421f3c000807900fa4f5c466801d010a2572044c00100de25fa03ac0130bea23e45bc847880cf01e403e8066809b00fc0268821011202ec000801d00ea03444bd80df013e031206fc89500260e0c47540d196f2022205dc001003a1fe403e807b0c123ec493281a50c6a0e4c5bc89828113000400e88210ff201f403d80890c123ec493281a50c6a49a41c989828113022446380131b750226000801d0112301c46140898702004c000801d24d223aa033c8dd24522382026c14f007f01342e2803f01110146000807d00f633fa01fc0b910421fe43e78051007e24dc000807500f201f41928b350c921a1449983130532249c92181a5245224ac491820d2045014602685c50002002402880ff1255014600089070d8a002403c807d007a1b9441087cf04d64964493403f8026235c01f86210702019c458403f8026235c0288629125615c4000807900fa24cc1c0924311621fec3ff857510461f544919193245200fa028c00100a217d44958183002a2cd44584051926602e441087f9248624ac028888316f2002a05cc3b1000102de00988aa815f004c46e4089910601461c1804c80030144044800100a20dec49e409b86f6238204bc37b06fa22aa048c37d12650216914894a80ff0dec475404d8026235a000c00106ce0212000c04d000222841c1928511fd00060448001231a0c0404b4001812221c403f80010122259400988ff0712026c8a9895681370484285926e8123004c1c4800722a6147a03fc00112ea256c00384f100f2084c04889110da61c142a3807e812325dc1098911000e13c403c855100ff0f1c431400180a20002026c01307110006026899900260244450800100f201f4005818b10ae0b6c03f899f123e36fc3528d0d15e211b405b407f8316268c03c80770cee18e404f8bc306ee15cc739404d802623fc04888a100ea0e8c0c5838111a20a6c03f92831016013463e409787022342048c3830113004c47f400180a2004c3db80891142062c42d891724e6061c1bb87030002020430b887a81130e0c47f408587121d32028c6b500260e24379403f924e25042ac8928802b01bc04b8013002a0dd41928182802b0a9401f838100b600547c3800b00a205f43ed8e9a80a312941d1818b043604dc63e403f8026005403782a51d2e01bc1c2838100b60a941be81ef202100561c080af00c202440428013054a0f94009837d11b20a9437488290fc2209c38d86e103061b6c3278649270600fc1508189013611dc02880150112404204dc67b068615ea00ac6250886112c04d8014815f021404bc013054a2922048c51300c1021603080850a261ba2042c6e1003a0e040098085007e4dec31a8821104e1f9c3fc871b0cfa024457b8097111a23bc3d24097802600749bd863507021b84042803f104e1c6c158867c8123044438880d0810b0074030838126f618d4009864f0222166428986e902f620843fc82ac80c3004c008400d8bf202142fa88cd001a4f5c030400d8bf200340c040858bf2122c46687f3061a18ac31491530d220504048809680c305040488060801b1ae47f3800c80db146c6e8831d1ec101a60aa82d08093479c2264015810a04ca008c38100b5001e1b685f900260054895800701ca02bc00a90cb2256001c5b5804900d201041f5806d00221d92034c015219644ac5b580b90091001e00a80310092001c2f9912b00d102be00980150092001c2f9912b16ce00c4034c15307d6140c18e8f6123be3bfa00ac0690dde1aa426480150bf217dc034832d000e02bc107927902823b8428184b6815f0cb40038d09002a17e4034832d000e1bbc35485f32196090405d80af1dcd02ee6af91f3218e09341ca828704f2010c40c8edf078a000c76782d30f3502be939814080d317e40348015009217cc2fb87cd07d602ec51a4069802a44ac03485f9254e08aa034c3c907020c5402485970dde1af45998015065a) (ReplayFast.packedGroup 6 0x23435c80150d6a01cc0174001802a1ad435c80011aba01cc35c86b50a3a1ae435b80150b0e344400c8d59077210dc1b182b919de33ec03c819f0071006600a85871a2215c46ad801f006e34cc06a80590cee113c86887b900fe351a000c015003e0ffc00c804f0916161c0198d6108ae344c01b8d3700b2007c33b80011a9500ce68980371a6e1adc35c83b9086e0d8c15c8cf119fa346c0b6819f0066352a027c6b907fe0bd400cc015003e1a8c6b28467091610bc056801f0d121a7c3814015803e1adc34f86b50d721a8c00c805500f6013c040808d079210bc21e848b0a7e3f9c6ae8d6319e611741da86890e020bcc25d80150762192c410872f0fce1e9c9ae8418811b2c940bf40818032007c2f88a2080f701ec5a88d6680f7006400f86b90916083a02ac04f0052338a027c0190d72007c35a8134807f1ad435c803f00531ad435c828e803300a400f80370de21a4435a86b90032013c2918a9e809f00a402b402f9a9e35441ff8cda805313c42c68b22803f015400f80290d6e1ad435c802f19c2334c03d8cdb010233442fd85cd043a33240278cdd07fa00fa040c02f164d01ee014802f19c2100c02bcb5119c500be014802f00ae2cbc03d4057805200bc02b8d5b080201ee5a88d6480af1adc35c8029003e349c02a86f1076e013c15c8b7f19e2346c2e6821c805f0ffc20484050d6a1ae401785231aa500be35a86b900ae1bc40174055805200dc69b8cd5006e101469886f107fe34cc017c04f03d1007e01785e70052015413b801e80f32d7468d40738b0a149a02ac27719ad00e601b8d331a8e34444188cee80532d4402a802f0b9a00a401b80730072338c69c8d5d07f6354c21e8cf31a8a087413b8d28807300a401b807919aa336466e82d500be0fe466d842f087a337c66484570072033c1598825037e073466790c919c901e601b86b50d721bc420384011a9e34cc21e82cd19de0acc0d0407399a234642008d1c80ab00a4232805519a23474203919f1a2d015601785e70bc6015401785cd006e1adc35c807319aa34ec68f840726fe34c48ac843d076e0d8c3918ceb05f233d2039c02f0de207a4219804f00e6348c2038cd280e71bc4350861b0d3e1c0c2e6821516561df48ac87b10e4601cc66d8ce719be0ecc22d84190a021ad435c81cb0a1e0942039c6b50d72101c5808d570a32143c0e58c7080ab00dc017869f0bc61c0c2f385cd19c634e46a68d691a52016406a82d526fe08743be918519e61ec4219804f1ac6354c1d9845b082e01ec03c85291ace06e48db402f8d6e1ad42fd4029850209bc0468d3d19ae016401b8d2f01aa1adc35c86bb000a0b4c02a8081057234fc2178073080200a46a0802f1a8a0a9422b8113023e209468781dd03c22022046ccd70d6a1ae420388ac81031adc350869f0d6a2c0a039cd3d087a33b2032c6b5115d015e2918d5c807f148c67140378d6a1ae41478523050a351200fcd4307fe34fa007d269007e00dc00f803f00ae002c01f91670d3e189487f801f001e3e1c032821703fe0294051825280cb3ce4382405780ca00fa00fc03f006e00fc101932b231a085c2ae801e80970074561403f809600fc36c800f00e60a1402b88da80e71d1401f404b9f0e00fc37f8073009621b410b404b913e1b6405f855f0e0900fe37085fb007e0d84140801d0026097c561403f8dc209b2007d269007e003c423403f807e012c2ac800b0a02190c9348f870f4a007436180130a8e158417e83ab03b60232025c03f1f0e1e9400e92690026012c9348f870f4a0074009803f0cc6190c17e80a51e562b0a025c703122e2b0a01fc3010756076c7c387a5003a1564934890500261b0c01f87030e0e245c047403f9f0e012c329803e80970c041d580571f0e1e943db92690ab2004c048808124e6012c8728c510cde22942f54081803a241436181db0a8e02040464091a4d2004c7c387a5003a156448286c306020eac0ed864d016a023e2a3808d91c63332045ce2d1ec6059c7d34089863e0522042c685052d000600080ec8107000408b407f8002036203ec001116901ee00087ae80f3000439f40778da2008203ac55d035101c6376821080db0e64009917a80cf146c003405796360eaa026c37b03d900fe0388bc9020d00360098b9b009a00fc613800d1932004c5cd8381165a0a4c6458273030500360098a251736003462c8497007e309c2f98c8f11521b341f580570f8e13ac0a9814f17dd003603680671906004c1b685f3001a323c64b808f0dfa324a033c51b00cd01b601f8c2680cf17cc9b08c8f07d6289402b8bef02a601b202bc503144901361c18ab2807f0dec0098b9a803f1c1c00f8590806f03040c289608043008435c8013006242c40464021802600c410c803716f2008450c803f145a019c51e8a37009a290402b86012481015e0418a090026027c0108411242e015c0fc81db009a290451b80ab08ee18cc0418a09007e28b40338a3d002621cc03a8a2300ee290c91a819101f2145a03bc651102a15fa03ac09f242e4a3416f885a809b020c5048309114a121a010c0130062086401b808314120134520830900ea0a3401f8a19145a019c51e8b79146e48ac3ff87d5168e290c4808021144501360338a3d00ea0a3401b8a19010628240098031009a1fec3f183831372027c32d935f146d)) (q (ReplayFast.packedGroup 6 0xa7c23f8e9100160adc7dc400d86ce001409d40098006001c00482870dda0e9a004c003000e1bb4002836700ce00242fc800d043e275c434801d0521003600180090be6001c376800506ce019c10883f307e2030c872802702b221a414840098006001c2f98367000a11f41f886ed00ce07ec2fc821f0421001600180670051000e00980090005000609280010026000e00a802a800317dc1b69279000e13c403385f306da004c000839902820034770800f016616142c58a211dd221a475e8ee308ba070402f83fb1b2245b4143828304f2000c76c8ec904d20012007c3f7080a3b8c1138d90801b019c009814106da00042f9800709e21f34771800d01660ffc6c8828723ce0eb2006c06723860db400080130282001c1cc85710b0a162c85f843d1dd23af46c88003019a070417b814f011227f2000c001024a004c00f836d112604940098001003e008c12485f30caa0db41338099074e0bc433e880f0fd20ba42fb8a9c80130054019800e80030454000801b00ce1f4c1018043036219b4004400180620004035866d06e90006012859100ce04540108013006a133c35486b1001a00048e48037002e0a2401740378b221f4c21f9152806b00942c881151b0a006a00bc551002d00be045802f1b6a05846e6402f822a0fec0b680d6804b00941b089d8804b04540338021006a161401784cf0d521ac4012828900d200dc06b8405105d00de0b681611b560fdc6d6402f822a019c0108035002600bc00d403589a2164c2c790bf141605ba018c2030037019c009883d0055005e00d811b002d00b67a381611f1d0026004807680430024010402b801208e200fc00911e1006e0048bc4802f002456a400f8012006c934802a801b12940064009802a49a40048013001e053c718400f802a01bc00985b900120ec441087bf001e404404281190019003e01885b90012004c5248501002e003c006802d003e192416081510c1e4dea018c183002629240188685001900c60098d7508c6060a016ce97232616e41388325001100ae00a8b4100262eba011c031004600b428d80350606161c009802b008e01c444f91f2805700b41818587002600ac00f4023805a146c01a80230606161c2ae855f0ab2004c0638031006e00ac3a64037812a11140db80451afa189486e4031805a146c01a83030b0e005400985f70dda01540188287074e2922018c013028201c48e191a90da235ec0188381164100d601686d30b0a1c12016c039009a01541ca848d009a00d402a839521960a1406586d306ca097413b85f70bf200540278b3f005a273a01ac04d00ae015400a80070cee12340ec804d21961b4c0658c230bee17cc12e8277009e00ec01f802d809a018c24680410096001c2ac800d0da6004c16583030abe05bc492805900321784075802d006a00f405080db07f200da01ec9db007a017406e816902e60b9a02ec66b05a62b6416e840b212e20940e3841320f1016621f801e80770054009803b006101063698040809f0134065804b0da6013c020c0410605015e1ca80558be60982027c04f00aa015c1538fbf08023f0a02bd00d08020b7202ac04f080e0fec16e82a71f91013e02a804f054e37d41fc8df080ab37541538dee809f375c1fc8dda809b0a24865404b8502432a020c5590abe01d201bc2eb006e028201cd0cb06ca00e201ec1bd037627da01cc74d017a1b4c01e825d0e9a00e410082552196001c1448281050a17cc2fb85590aba06a4953804100324572020d0cb00321104043803f967602c457a403d802600540038a48807703244e440398b2610ec00f403782d6371a000c001186100960008024806b000433f40338002459a014c001030100768f581590952133a007d3230152454a004c1830011002e00084df04450026000800b002600249368e308017002c00a8029003a1414007803310421efc1c089c907ea2c52014c367003a0054005800f0dc200a400689710702034c4e48519214a207c3e2839a80530d9c00e80150052070c5614033a2522fb2017c0010de6080c015402986ce005400086f3094a012c42d8203031649c200fc0010de5002e000801d001e0d9c1cc88e716c22ec4362800b175a00a43718827103e1c6c855801f054a020c9368110803f00741b38b610d8a002c5d680290dc6209c38d800f1762007c020847f00763c7c33d8111175218d402e91770019007e0008367001600745d6800f1762007c101896f0069007e1b3804a80170d9c00e802f15c2002c1868367070a4634533400b95c2007c1c2800b14cd00be000891e80531464018401f80024a2a006d269000200a400f8c1f185a0032014c001001a0d9c8588c2d24d237aa00fc001216201b200cc0011859005600090b0801b004c006838304fe00545bc8b90802b00341c1801517324a9c13f40158b720052006c27f14c601340068b191561003600c827f007a2aac00680ff1559003613f8019007a2aac2fa8aaf14c60134007800d14ee1b141bd8887054a42cc31c8225215e1b940e6838d104e1c6c03e90268033298c0a7804c802b00545318aab00de013200ac38306fe2e440378b6e800300a4000828900c9000600a8019000200fc2008409003e122c6ad40199646000602b8001002b007c00a85f123e5000600a86b50d7200040468019080a0fec0398d5a8033) (q (ReplayFast.packedGroup 3 0x1400380010a3d0016001836d0006002400284410e99001641e80030012092c005800d000600141b38979163d0036001800b001217cc0a783d9000a0d9c09d8003000e0024263800506ce019c88f800f001a1b4c12e805b15e6005c527400f8792003445e8b3116720144579400d800613c423f80b3001e43544ec89a10c8205b45c9400b8006084c00483d9000600344bc8367001217cc3e6800500ce002c008838114da014c5da81e707d6054c7c690d51e85002e0018007001a1bac00484c700ce002c12e800f08fe018200bc15311bd003e00184f101660124016400b8006001c3758009098200140338399070a) (ReplayFast.packedGroup 0 0x99269002a000c00c80011c61000e52480018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33425 : (runProg 6 (evenMask 217) (s33425,get4 s33425 0) p33425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h43 h64 h76 h84 h93 h95 h100 h102 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33425 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,Z7639,(R u1 Z5 1)⟩,⟨Z799,(R Z4832 u76 76),Z799,Z799⟩,⟨(R u36 Z1827 36),Z5499,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2735,Z6834,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4070,Z7824,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4963,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u36 Z2048 36),Z5821,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6961 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4310,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1219 84),Z5239,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u43 (R u36 Z2250 36) 43),(R Z6194 u28 28),(R u43 (R u36 Z2250 36) 43),(R u43 (R u36 Z2250 36) 43)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7155,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z621,Z4686,Z621,Z621⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5375,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2479 u64 64),Z6726,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3503,Z7437,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,Z7705,(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R Z4879 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1899 102),Z5628,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 Z2800 126),Z6858,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z294,Z4115,Z294,Z294⟩,⟨(R u93 Z1067 93),Z5017,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z5845,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u121 Z2951 121),Z7017,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z456,Z4430,Z456,Z456⟩,⟨(R u121 Z1270 121),Z5285,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6410 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3341,Z7208,Z3341,Z3341⟩⟩,⟨⟨(R u30 Z664 30),Z4726,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u30 Z1620 30),Z5399,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u57 Z2521 57),Z6749,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3610,Z7468,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3899,(R Z7745 u28 28),(R u1 Z45 1)⟩,⟨(R Z890 u20 20),(R Z4901 u76 76),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u102 Z1969 102),Z5647,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2833,Z6884,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z330 71),Z4230,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1112,Z5043,Z1112,Z1112⟩,⟨Z2164,Z5868,Z2164,Z2164⟩,⟨(R u57 Z3020 57),Z7075,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4467,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1341,Z5301,Z1341,Z1341⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6546 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3386,(R Z7249 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),(R Z4771 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z5415,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6782,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3710,Z7541,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4022 u76 76),(R Z7787 u95 95),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z941 u20 20),Z4942,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1997 7),Z5772,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2864,Z6903,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z362 71),Z4283,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z5202,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2207 43),Z6010,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3071,(R Z7129 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z547,Z4634,Z547,Z547⟩,⟨(R u84 Z1425 84),Z5321,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2441,Z6654,Z2441,Z2441⟩,⟨Z3445,Z7274,Z3445,Z3445⟩⟩,⟨⟨Z764,(R Z4795 u76 76),Z764,Z764⟩,⟨(R Z1762 u100 100),Z5469,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2644 116),(R Z6808 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3762,(R Z7593 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R Z7647 u28 28),(R u1 Z15 1)⟩,⟨(R Z806 u76 76),(R Z4836 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u36 Z1836 36),Z5505,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6840 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z268,Z4091,Z7831,Z268⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4983,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u102 Z2059 102),Z5826,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u116 Z2910 116),(R Z6982 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4329,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1223,Z5243,Z1223,Z1223⟩,⟨Z2254,Z6222,Z2254,Z2254⟩,⟨(R (R Z3263 u95 95) u125 125),Z7181,(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R u93 Z631 93),Z4702,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1559,Z5379,Z1559,Z1559⟩,⟨Z2489,Z6733,Z2489,Z2489⟩,⟨Z3521,(R (R Z7444 u28 28) u95 95),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,Z7712,(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z4885 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1905 102),Z5632,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z2809 126),Z6864,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4190,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 Z1078 30),Z5029,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2119 121),Z5852,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2956 121),Z7038,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z462,Z4443,Z462,Z462⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5289,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2295,Z6434,Z2295,Z2295⟩,⟨Z3355,Z7219,Z3355,Z3355⟩⟩,⟨⟨Z680,(R Z4736 u76 76),Z680,Z680⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5403,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2538 121),(R Z6754 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3639,Z7474,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3959,(R Z7750 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z902 84),Z4924,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5651,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2839,Z6888,Z2839,Z2839⟩⟩,⟨⟨Z334,Z4240,Z334,Z334⟩,⟨(R Z1126 u94 94),Z5049,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2183 u110 110),Z5954,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7085 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z493,Z4564,Z493,Z493⟩,⟨(R Z1364 u28 28),Z5305,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u43 Z2402 43),(R Z6578 u95 95),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3413,(R Z7253 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),(R Z4778 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z5435,Z1712,Z1712⟩,⟨(R u116 Z2602 116),Z6788,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3719,Z7548,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,(R Z4031 u76 76),Z7800,Z141⟩,⟨(R u84 Z952 84),Z4947,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2013 71),Z5777,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2869,Z6909,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z366 71),Z4290,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z5206,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2212 43),Z6030,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7134 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z553,Z4650,Z553,Z553⟩,⟨Z1433,Z5325,Z1433,Z1433⟩,⟨(R Z2450 u107 107),Z6698,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3469,Z7286,Z3469,Z3469⟩⟩,⟨⟨Z774,(R Z4800 u76 76),Z774,Z774⟩,⟨(R u36 Z1771 36),Z5482,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2665,Z6814,Z2665,Z2665⟩,⟨Z3778,Z7605,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,Z7668,(R u65 Z21 65)⟩,⟨(R Z810 u76 76),(R Z4862 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1871,Z5611,Z1871,Z1871⟩,⟨Z2755,(R Z6845 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u102 Z286 102),Z4096,Z7845,(R u102 Z286 102)⟩,⟨(R Z1044 u29 29),Z4987,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2076,Z5833,Z2076,Z2076⟩,⟨(R Z2928 u128 128),(R Z6996 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4343,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1232,Z5269,Z1232,Z1232⟩,⟨Z2258,Z6322,Z2258,Z2258⟩,⟨Z3323,Z7194,Z3323,Z3323⟩⟩,⟨⟨Z647,Z4707,Z647,Z647⟩,⟨(R Z1574 u29 29),Z5391,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6738 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3547,(R Z7449 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,Z7724,(R u1 Z37 1)⟩,⟨Z871,(R Z4889 u76 76),Z871,Z871⟩,⟨(R u102 Z1953 102),Z5637,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 Z2816 126),Z6869,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4203,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1087 30),Z5034,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2136,Z5858,Z2136,Z2136⟩,⟨(R u121 Z2963 121),(R Z7043 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z473,Z4453,Z473,Z473⟩,⟨(R u30 Z1305 30),Z5293,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6502,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3373,Z7227,Z3373,Z3373⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4745 u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),Z5407,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6759,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z7505,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3982 u76 76),(R Z7759 u28 28),(R u65 Z69 65)⟩,⟨Z907,Z4931,Z907,Z907⟩,⟨(R u7 Z1984 7),Z5763,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2852,(R Z6892 u95 95),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z338 7),Z4247,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),Z5054,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2188 u110 110),Z5974,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7097 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u43 Z500 43),Z4574,(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R Z1389 u95 95),Z5309,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u43 Z2413 43),Z6610,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3422,(R Z7261 u95 95),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),(R Z4782 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1732,Z5439,Z1732,Z1732⟩,⟨Z2632,Z6794,Z2632,Z2632⟩,⟨Z3737,(R Z7568 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4043 u76 76),Z7811,(R u84 Z179 84)⟩,⟨(R u84 Z1001 84),Z4951,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2021 71),Z5784,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2875,Z6920,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z370 71),Z4297,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,Z5214,Z1182,Z1182⟩,⟨Z2242,Z6082,Z2242,Z2242⟩,⟨(R u126 Z3204 126),(R Z7141 u95 95),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z561,Z4662,Z561,Z561⟩,⟨(R u93 Z1490 93),Z5345,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2454,Z6716,Z2454,Z2454⟩,⟨Z3488,Z7388,Z3488,Z3488⟩⟩,⟨⟨Z780,(R Z4808 u76 76),Z780,Z780⟩,⟨(R (R Z1815 u100 100) u107 107),Z5488,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6822,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3786,Z7612,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R Z7690 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z819 1),(R Z4866 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1894 u38 38),Z5615,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2764,(R Z6851 u95 95),Z2764,Z2764⟩⟩,⟨⟨Z290,Z4106,Z290,Z290⟩,⟨(R u93 Z1054 93),Z5013,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2089 57),Z5837,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2946 57),Z7011,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z446,Z4356,Z446,Z446⟩,⟨(R u57 Z1251 57),Z5273,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u36 Z2262 36),Z6374,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3328,Z7203,Z3328,Z3328⟩⟩,⟨⟨(R u30 Z655 30),Z4715,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1606,Z5395,Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z6743,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z7461,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R (R Z7737 u28 28) u95 95),(R u1 Z41 1)⟩,⟨Z884,(R Z4893 u76 76),Z884,Z884⟩,⟨(R u102 Z1960 102),Z5641,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2827,Z6875,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z326 71),Z4215,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,Z5038,Z1105,Z1105⟩,⟨(R (R Z2159 u46 46) u58 58),Z5862,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7049,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z485,Z4461,Z485,Z485⟩,⟨(R Z1336 u94 94),Z5297,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2334,Z6518,Z2334,Z2334⟩,⟨Z3380,Z7241,Z3380,Z3380⟩⟩,⟨⟨Z705,(R Z4749 u76 76),Z705,Z705⟩,⟨(R u65 Z1692 65),Z5411,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6774,Z2560,Z2560⟩,⟨Z3689,(R Z7526 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3990 u76 76),(R Z7769 u95 95),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z4935,Z917,Z917⟩,⟨(R u7 Z1992 7),Z5767,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2859,Z6896,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z342 7),Z4264,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z5195,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2200 43),(R Z5994 u95 95),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u121 Z3055 121),(R Z7118 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4622,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1393 u95 95),Z5314,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2430,Z6630,Z2430,Z2430⟩,⟨Z3434,Z7269,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z749 71),(R Z4791 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1755 102),Z5465,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2637 u52 52),Z6801,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3756,(R Z7589 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4057,Z7819,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4959,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u36 Z2035 36),Z5788,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2888,Z6942,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z395 1),Z4303,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1207 u20 20),Z5219,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2246 43),Z6138,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7149,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z571 u28 28),Z4675,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5349,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2472,Z6720,Z2472,Z2472⟩,⟨Z3495,(R Z7413 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z787,(R Z4812 u76 76),Z787,Z787⟩,⟨(R u36 Z1820 36),Z5495,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6829 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3803,Z7624,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,Z7640,(R u1 Z6 1)⟩,⟨Z800,(R Z4833 u76 76),Z800,Z800⟩,⟨(R u36 Z1829 36),Z5501,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2738,Z6835,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4071,Z7826,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4964,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2050,Z5822,Z2050,Z2050⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6964,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4311,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),Z5240,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u43 (R u36 Z2251 36) 43),Z6202,(R u43 (R u36 Z2251 36) 43),(R u43 (R u36 Z2251 36) 43)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z7163,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R Z625 u29 29),Z4691,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5376,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6727,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3505,Z7439,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,Z7707,(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z4881 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1900 102),Z5629,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u126 Z2803 126),Z6859,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4117,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1072,Z5018,Z1072,Z1072⟩,⟨(R u57 Z2100 57),Z5848,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2952 121),Z7018,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z459,Z4431,Z459,Z459⟩,⟨(R u121 Z1271 121),Z5286,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6418,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3351,Z7210,Z3351,Z3351⟩⟩,⟨⟨(R u30 Z669 30),Z4731,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1649,Z5400,Z1649,Z1649⟩,⟨(R u57 Z2524 57),Z6750,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3611,Z7469,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3915,(R Z7747 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),(R Z4903 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5648,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2834,Z6885,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z331 71),Z4231,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,Z5044,Z1114,Z1114⟩,⟨Z2166,Z5869,Z2166,Z2166⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7077,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R Z490 u76 76),Z4561,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1352,Z5302,Z1352,Z1352⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6550 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3388,(R Z7250 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),(R Z4774 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5416,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6783 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3713,Z7542,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4023 u76 76),(R Z7790 u95 95),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),Z4944,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2007 71),Z5773,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2865,Z6905,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z363 71),Z4286,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z5203,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2208 43),Z6014,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7130 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z548,Z4642,Z548,Z548⟩,⟨Z1427,Z5322,Z1427,Z1427⟩,⟨Z2443,Z6658,Z2443,Z2443⟩,⟨Z3446,Z7275,Z3446,Z3446⟩⟩,⟨⟨Z765,(R Z4796 u76 76),Z765,Z765⟩,⟨Z1765,Z5470,Z1765,Z1765⟩,⟨(R u116 Z2645 116),Z6810,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3763,(R Z7594 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R Z7648 u28 28),(R u1 Z18 1)⟩,⟨(R Z807 u76 76),(R Z4837 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5506,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6841 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z269 u38 38),Z4093,Z7833,(R Z269 u38 38)⟩,⟨(R u84 Z1017 84),Z4984,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z2070 102),Z5827,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u116 Z2916 116),Z6985,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4331,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1225 84),Z5244,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2255,Z6266,Z2255,Z2255⟩,⟨Z3317,Z7184,Z3317,Z3317⟩⟩,⟨⟨(R u93 Z635 93),Z4703,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1560,Z5380,Z1560,Z1560⟩,⟨Z2498,Z6734,Z2498,Z2498⟩,⟨Z3524,(R Z7445 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,Z7713,(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R Z4886 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,Z5634,Z1914,Z1914⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6865,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4191,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,Z5030,Z1079,Z1079⟩,⟨(R u121 Z2126 121),Z5853,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2957 121),Z7039,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z464,Z4447,Z464,Z464⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5290,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2306,Z6438,Z2306,Z2306⟩,⟨Z3357,Z7220,Z3357,Z3357⟩⟩,⟨⟨Z683,(R Z4738 u76 76),Z683,Z683⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5404,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2541 121),Z6756,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,Z7479,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3963,(R Z7751 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z903 84),Z4927,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5652,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2848,Z6889,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z335 7),Z4242,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1127 u94 94),Z5051,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2185 u110 110),Z5958,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3031 57),Z7088,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z496,Z4567,Z496,Z496⟩,⟨(R Z1365 u28 28),Z5306,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,(R Z6582 u95 95),Z2404,Z2404⟩,⟨Z3415,(R Z7254 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),(R Z4779 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1715 36),Z5436,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2611,Z6789,Z2611,Z2611⟩,⟨Z3722,Z7549,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4034 u76 76),Z7804,(R u36 Z156 36)⟩,⟨Z969,Z4948,Z969,Z969⟩,⟨(R u71 Z2016 71),Z5778,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2872,Z6910,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z367 71),Z4291,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),Z5207,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2213 43),Z6058,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u116 Z3105 116),(R Z7136 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z555,Z4654,Z555,Z555⟩,⟨(R u84 Z1435 84),Z5326,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2451,Z6706,Z2451,Z2451⟩,⟨Z3470,Z7287,Z3470,Z3470⟩⟩,⟨⟨Z776,(R Z4803 u76 76),Z776,Z776⟩,⟨(R u43 (R u36 Z1773 36) 43),Z5484,(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩,⟨(R u116 Z2693 116),Z6815,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3780,Z7607,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,Z7669,(R u65 Z22 65)⟩,⟨Z811,(R Z4863 u76 76),Z811,Z811⟩,⟨Z1885,Z5612,Z1885,Z1885⟩,⟨Z2757,(R Z6847 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z287,Z4098,Z7847,Z287⟩,⟨Z1046,Z4988,Z1046,Z1046⟩,⟨(R Z2081 u100 100),Z5834,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2939 57),(R Z6997 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4350,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z5270,Z1235,Z1235⟩,⟨(R u36 Z2259 36),Z6330,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3325,Z7195,Z3325,Z3325⟩⟩,⟨⟨Z652,Z4710,Z652,Z652⟩,⟨(R Z1577 u29 29),Z5392,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6740,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3550,(R Z7450 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,Z7729,(R u1 Z38 1)⟩,⟨Z873,(R Z4890 u76 76),Z873,Z873⟩,⟨(R u102 Z1954 102),Z5638,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6870,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4204,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,Z5035,Z1088,Z1088⟩,⟨Z2145,Z5859,Z2145,Z2145⟩,⟨(R (R u121 Z2964 121) u125 125),Z7045,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z476,Z4455,Z476,Z476⟩,⟨(R (R Z1312 u28 28) u58 58),Z5294,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6506,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3375,(R Z7228 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4746 u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),Z5408,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6760,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,Z7508,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3984 u76 76),(R Z7762 u28 28),(R u65 Z70 65)⟩,⟨Z908,Z4932,Z908,Z908⟩,⟨(R u7 Z1986 7),Z5764,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2853,Z6893,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z339 7),Z4261,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z5055,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2194 43),Z5978,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u121 Z3045 121),Z7100,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u43 Z503 43),Z4575,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R Z1390 u95 95),Z5310,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2415,Z6614,Z2415,Z2415⟩,⟨Z3425,Z7265,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z740 71),(R Z4783 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1737 u38 38),Z5440,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2633,Z6795,Z2633,Z2633⟩,⟨Z3738,(R Z7578 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4044 u76 76),Z7812,(R (R Z189 u76 76) u100 100)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4953,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u71 Z2022 71),Z5785,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2876,Z6931,Z2876,Z2876⟩⟩,⟨⟨Z387,Z4298,Z387,Z387⟩,⟨Z1197,Z5215,Z1197,Z1197⟩,⟨(R u43 Z2243 43),Z6086,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7145,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z564,Z4666,Z564,Z564⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z5346,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨Z2459,Z6717,Z2459,Z2459⟩,⟨Z3489,(R Z7402 u95 95),Z3489,Z3489⟩⟩,⟨⟨Z782,(R Z4809 u76 76),Z782,Z782⟩,⟨(R (R Z1816 u100 100) u107 107),Z5490,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6824,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3787,Z7613,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R Z7692 u28 28),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R Z4867 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1896 u38 38),Z5616,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2766 u125 125),(R Z6852 u95 95),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u102 Z291 102),Z4109,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1058 93),Z5014,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u57 Z2093 57),Z5840,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2947 57),Z7012,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z452,Z4358,Z452,Z452⟩,⟨(R Z1256 u29 29),Z5274,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2280,Z6382,Z2280,Z2280⟩,⟨Z3335,Z7204,Z3335,Z3335⟩⟩,⟨⟨Z657,Z4718,Z657,Z657⟩,⟨(R u30 Z1608 30),Z5396,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u57 Z2515 57),Z6744,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3579,Z7463,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R Z7741 u28 28),(R u1 Z42 1)⟩,⟨(R Z885 u20 20),(R Z4897 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1962 102),Z5642,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2828,Z6877,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z327 71),Z4223,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1106,Z5039,Z1106,Z1106⟩,⟨(R Z2160 u58 58),Z5864,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7061,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z486,Z4462,Z486,Z486⟩,⟨(R Z1337 u94 94),Z5298,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2336,Z6530,Z2336,Z2336⟩,⟨Z3382,Z7243,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),(R Z4750 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5412,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6775,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3696,(R Z7527 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3998 u76 76),(R Z7771 u95 95),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z4936,Z928,Z928⟩,⟨(R u7 Z1993 7),Z5768,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2860,Z6897,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z343 7),Z4274,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),Z5198,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2202 43),Z5998,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R u121 Z3057 121),Z7121,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4623,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1421,Z5317,Z1421,Z1421⟩,⟨Z2431,Z6634,Z2431,Z2431⟩,⟨Z3437,Z7271,Z3437,Z3437⟩⟩,⟨⟨Z758,(R Z4792 u76 76),Z758,Z758⟩,⟨(R u102 Z1756 102),Z5466,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2638 u52 52),Z6802,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3758,(R Z7590 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4058,Z7820,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1007 84),Z4960,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u36 Z2036 36),Z5817,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6943,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4305,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1210,Z5220,Z1210,Z1210⟩,⟨(R u43 (R u36 Z2247 36) 43),Z6142,(R u43 (R u36 Z2247 36) 43),(R u43 (R u36 Z2247 36) 43)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7152,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z572 u28 28),Z4679,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5350,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6723,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3498,Z7416,Z3498,Z3498⟩⟩,⟨⟨Z788,(R Z4828 u76 76),Z788,Z788⟩,⟨(R u36 Z1822 36),Z5496,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6831,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3805,Z7626,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R Z7644 u28 28),(R u1 Z7 1)⟩,⟨Z804,(R Z4834 u76 76),Z804,Z804⟩,⟨(R u36 Z1831 36),Z5503,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6836,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4082,Z7827,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4965,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z2054 u38 38),Z5824,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u116 Z2905 116),(R Z6972 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4318,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1221 84),Z5241,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u43 Z2252 43),Z6206,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z7164,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u93 Z628 93),Z4695,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5377,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2485,Z6728,Z2485,Z2485⟩,⟨Z3506,Z7440,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,Z7708,(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R Z4882 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1902 102),Z5630,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6860,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4118,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,Z5019,Z1076,Z1076⟩,⟨(R u121 Z2115 121),Z5849,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),Z7019,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z460,Z4437,Z460,Z460⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5287,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6422,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3352,Z7211,Z3352,Z3352⟩⟩,⟨⟨(R Z674 u46 46),(R Z4734 u76 76),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5401,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u57 Z2525 57),Z6751,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3613,Z7470,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3947,(R Z7748 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z892 84),Z4921,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5649,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2836,Z6886,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z332 71),Z4235,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1123 u94 94),Z5046,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2171,Z5871,Z2171,Z2171⟩,⟨(R u57 Z3022 57),Z7078,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z491,Z4562,Z491,Z491⟩,⟨Z1355,Z5303,Z1355,Z1355⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6554 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3390,(R Z7251 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),(R Z4776 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z5417,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2589 116),Z6785,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3716,Z7543,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4026 u76 76),Z7798,(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,Z4945,Z943,Z943⟩,⟨(R u71 Z2010 71),Z5775,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2866,Z6906,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z364 71),Z4288,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),Z5204,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2209 43),Z6018,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7132 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z550,Z4643,Z550,Z550⟩,⟨(R u84 Z1429 84),Z5323,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2448 u107 107),Z6674,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3449,Z7283,Z3449,Z3449⟩⟩,⟨⟨Z770,(R Z4797 u76 76),Z770,Z770⟩,⟨(R u43 (R u36 Z1767 36) 43),Z5471,(R u43 (R u36 Z1767 36) 43),(R u43 (R u36 Z1767 36) 43)⟩,⟨(R u116 Z2647 116),Z6811,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3775,(R Z7596 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,Z7660,(R u65 Z19 65)⟩,⟨Z808,(R Z4860 u76 76),Z808,Z808⟩,⟨(R (R u36 Z1842 36) u52 52),Z5609,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R Z2745 u61 61),(R Z6843 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z270 u38 38),Z4094,Z7834,(R Z270 u38 38)⟩,⟨Z1023,Z4985,Z1023,Z1023⟩,⟨(R u102 Z2071 102),Z5830,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2920,Z6988,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z427 65),Z4338,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1226 84),Z5245,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u36 Z2256 36),Z6270,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3319,Z7188,Z3319,Z3319⟩⟩,⟨⟨(R u93 Z641 93),Z4704,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1571,Z5381,Z1571,Z1571⟩,⟨(R (R Z2501 u110 110) u128 128),Z6735,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3545,(R Z7446 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z7714,Z35⟩,⟨Z859,(R Z4887 u76 76),Z859,Z859⟩,⟨Z1923,Z5635,Z1923,Z1923⟩,⟨(R u126 Z2813 126),Z6866,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4192,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u30 Z1081 30),Z5032,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2128 121),Z5855,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2961 121),Z7040,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z465,Z4448,Z465,Z465⟩,⟨Z1288,Z5291,Z1288,Z1288⟩,⟨Z2310,Z6478,Z2310,Z2310⟩,⟨Z3359,Z7222,Z3359,Z3359⟩⟩,⟨⟨Z689,(R Z4741 u76 76),Z689,Z689⟩,⟨(R (R Z1658 u94 94) u128 128),Z5405,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2542 121),Z6757,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3658,(R Z7491 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3967,(R Z7753 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z904 84),Z4929,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1977,Z5761,Z1977,Z1977⟩,⟨Z2850,Z6890,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z336 7),Z4243,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1128 u94 94),Z5052,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2186,Z5962,Z2186,Z2186⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7090,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u43 Z497 43),Z4571,(R u43 Z497 43),(R u43 Z497 43)⟩,⟨Z1370,Z5307,Z1370,Z1370⟩,⟨(R u43 Z2407 43),(R Z6586 u95 95),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3417,(R Z7256 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z725 7),(R Z4780 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1720,Z5437,Z1720,Z1720⟩,⟨Z2613,Z6790,Z2613,Z2613⟩,⟨Z3733,Z7557,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4038 u76 76),Z7808,(R u36 Z159 36)⟩,⟨(R u84 Z998 84),Z4949,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2018 71),Z5779,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2873,Z6912,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z368 71),Z4295,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),Z5209,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2214 43),(R Z6062 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u116 Z3117 116),(R Z7138 u95 95),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z557,Z4655,Z557,Z557⟩,⟨(R u84 Z1438 84),Z5342,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2452 u107 107),Z6713,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3471,(R Z7322 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z777,(R Z4806 u76 76),Z777,Z777⟩,⟨(R (R Z1813 u100 100) u107 107),Z5486,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6818,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3782,Z7608,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R (R Z7688 u28 28) u95 95),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z4864 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,Z5613,Z1888,Z1888⟩,⟨Z2758,(R Z6848 u95 95),Z2758,Z2758⟩⟩,⟨⟨(R u102 Z288 102),Z4099,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1051 93),Z4989,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2083,Z5835,Z2083,Z2083⟩,⟨(R u57 Z2940 57),(R Z7002 u95 95),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,Z4351,Z440,Z440⟩,⟨(R u57 Z1239 57),Z5271,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2260 36),Z6334,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3326,Z7197,Z3326,Z3326⟩⟩,⟨⟨Z653,Z4711,Z653,Z653⟩,⟨Z1578,Z5393,Z1578,Z1578⟩,⟨Z2507,Z6741,Z2507,Z2507⟩,⟨Z3559,(R Z7452 u28 28),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R (R Z7734 u28 28) u95 95),(R u1 Z39 1)⟩,⟨Z882,(R Z4891 u76 76),Z882,Z882⟩,⟨(R u102 Z1956 102),Z5639,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2825,Z6871,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),Z4213,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1090 30),Z5036,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2151,Z5860,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7046,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z483,Z4456,Z483,Z483⟩,⟨Z1317,Z5295,Z1317,Z1317⟩,⟨(R (R Z2320 u46 46) u61 61),Z6510,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3376,(R Z7238 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4747 u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),Z5409,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z6761,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3668,Z7515,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3986 u76 76),(R Z7763 u28 28),(R u65 Z71 65)⟩,⟨Z909,Z4933,Z909,Z909⟩,⟨(R u7 Z1987 7),Z5765,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2854,Z6894,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z340 7),Z4262,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),Z5056,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2196 43),Z5986,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u121 Z3046 121),Z7102,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u43 Z509 43),Z4578,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1391,Z5311,Z1391,Z1391⟩,⟨Z2425,Z6618,Z2425,Z2425⟩,⟨Z3427,Z7267,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),(R Z4786 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1743 102),Z5441,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2634 u52 52),Z6798,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3739,Z7581,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z194,(R Z4046 u76 76),Z7814,Z194⟩,⟨(R u84 Z1004 84),Z4956,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2023 71),Z5786,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2877,(R Z6936 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z389 1),Z4299,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),Z5216,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 (R u36 Z2244 36) 43),Z6126,(R u43 (R u36 Z2244 36) 43),(R u43 (R u36 Z2244 36) 43)⟩,⟨Z3211,Z7147,Z3211,Z3211⟩⟩,⟨⟨(R Z569 u28 28),Z4667,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z5347,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨Z2461,Z6718,Z2461,Z2461⟩,⟨Z3491,Z7406,Z3491,Z3491⟩⟩,⟨⟨Z783,(R Z4810 u76 76),Z783,Z783⟩,⟨(R Z1817 u107 107),Z5493,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6825,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3789,Z7614,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R Z7693 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z825 1),(R Z4876 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1897,Z5625,Z1897,Z1897⟩,⟨(R Z2767 u125 125),Z6856,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u102 Z292 102),Z4110,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1060 93),Z5015,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5841,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7013,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z453,Z4362,Z453,Z453⟩,⟨(R u121 Z1265 121),Z5275,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6386,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3337,(R Z7205 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u30 Z658 30),Z4722,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u30 Z1609 30),Z5397,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u57 Z2516 57),Z6745,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3602,Z7464,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R Z7743 u28 28),(R u1 Z43 1)⟩,⟨(R Z887 u20 20),(R Z4899 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1963 102),Z5643,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2829,Z6878,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z328 71),Z4225,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,Z5040,Z1108,Z1108⟩,⟨(R (R Z2161 u46 46) u58 58),Z5865,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3018,(R Z7072 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z487 u76 76),Z4463,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1339 u94 94),Z5299,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2339,(R Z6538 u28 28),Z2339,Z2339⟩,⟨Z3384,Z7244,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R Z4768 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z5413,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6779,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3707,(R Z7532 u95 95),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4010 u76 76),(R Z7777 u95 95),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),Z4937,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1995 7),Z5770,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2862,Z6898,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z344 7),Z4275,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),Z5200,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2204 43),Z6002,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u121 Z3059 121),Z7123,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4627,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u84 Z1422 84),Z5319,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2435,Z6638,Z2435,Z2435⟩,⟨Z3441,Z7272,Z3441,Z3441⟩⟩,⟨⟨Z759,(R Z4793 u76 76),Z759,Z759⟩,⟨(R u102 Z1757 102),Z5467,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 Z2640 116),Z6806,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3759,(R Z7591 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4059,Z7822,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4961,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2038,Z5819,Z2038,Z2038⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6952,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4306,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1213 84),Z5221,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u43 Z2248 43),Z6150,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7153,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4682,Z599,Z599⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5351,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6724,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3500,Z7418,Z3500,Z3500⟩⟩,⟨⟨Z794,(R Z4830 u76 76),Z794,Z794⟩,⟨(R u36 Z1823 36),Z5497,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2719,Z6832,Z2719,Z2719⟩,⟨Z3806,Z7627,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R Z7645 u28 28),(R u1 Z13 1)⟩,⟨(R Z805 u76 76),(R Z4835 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u36 Z1833 36),Z5504,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6839 u28 28) u95 95),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z247,Z4089,Z7829,Z247⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4981,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u102 Z2058 102),Z5825,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2908,Z6978,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z421 65),Z4319,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,Z5242,Z1222,Z1222⟩,⟨(R u36 Z2253 36),Z6218,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z7167,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z629,Z4699,Z629,Z629⟩,⟨(R u30 (R Z1521 u29 29) 30),Z5378,(R u30 (R Z1521 u29 29) 30),(R u30 (R Z1521 u29 29) 30)⟩,⟨Z2487,Z6731,Z2487,Z2487⟩,⟨Z3519,Z7441,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,Z7709,(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z4883 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1903 102),Z5631,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 Z2807 126),Z6863,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4119,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,Z5020,Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z5851,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),Z7027,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z461,Z4439,Z461,Z461⟩,⟨(R u121 Z1277 121),Z5288,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6430,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3353,(R Z7217 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z679,(R Z4735 u76 76),Z679,Z679⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5402,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2535 121),Z6753,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,Z7471,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3951,(R Z7749 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z901 84),Z4922,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5650,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2838,Z6887,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z333 71),Z4239,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1124 u94 94),Z5047,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2177,Z5872,Z2177,Z2177⟩,⟨(R u57 Z3029 57),Z7079,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z492 u76 76),Z4563,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1358,Z5304,Z1358,Z1358⟩,⟨Z2401,(R Z6574 u95 95),Z2401,Z2401⟩,⟨Z3412,(R Z7252 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z720 7),(R Z4777 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5433,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2598 116),Z6786,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3718,Z7547,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4030 u76 76),Z7799,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z947 84),Z4946,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2012 71),Z5776,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2868,(R Z6907 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z365 71),Z4289,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),Z5205,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2210 43),Z6026,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7133 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z551,Z4646,Z551,Z551⟩,⟨(R u84 Z1431 84),Z5324,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2449 u107 107),Z6690,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3458,Z7284,Z3458,Z3458⟩⟩,⟨⟨Z771,(R Z4798 u76 76),Z771,Z771⟩,⟨(R u43 (R u36 Z1770 36) 43),Z5472,(R u43 (R u36 Z1770 36) 43),(R u43 (R u36 Z1770 36) 43)⟩,⟨(R u116 Z2649 116),Z6813,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3776,(R Z7598 u95 95),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,Z7663,(R u65 Z20 65)⟩,⟨(R Z809 u76 76),(R Z4861 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5610,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2749,(R Z6844 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R Z272 u38 38),Z4095,Z7843,(R Z272 u38 38)⟩,⟨Z1027,Z4986,Z1027,Z1027⟩,⟨(R u102 Z2072 102),Z5831,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u116 Z2923 116),(R Z6994 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4342,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1228,Z5246,Z1228,Z1228⟩,⟨(R u36 Z2257 36),(R Z6310 u28 28),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3321,(R Z7192 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u93 Z644 93),Z4706,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1572,Z5390,Z1572,Z1572⟩,⟨(R (R Z2503 u110 110) u128 128),Z6737,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3546,(R Z7448 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,Z7723,(R u1 Z36 1)⟩,⟨Z864,(R Z4888 u76 76),Z864,Z864⟩,⟨(R u102 Z1951 102),Z5636,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6868,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4202,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,Z5033,Z1082,Z1082⟩,⟨(R Z2131 u107 107),Z5856,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2962 121),Z7042,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z472,Z4451,Z472,Z472⟩,⟨(R u30 Z1293 30),Z5292,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6494 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3372,Z7223,Z3372,Z3372⟩⟩,⟨⟨(R Z699 u94 94),(R Z4743 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1659,Z5406,Z1659,Z1659⟩,⟨(R u121 Z2544 121),Z6758,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3661,Z7494,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3974 u76 76),(R Z7754 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z905 84),Z4930,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1981 7),Z5762,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2851,(R Z6891 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z337 7),Z4246,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,Z5053,Z1129,Z1129⟩,⟨(R Z2187 u110 110),Z5970,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3033 57),Z7091,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z499,Z4573,Z499,Z499⟩,⟨(R Z1388 u95 95),Z5308,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2409,Z6602,Z2409,Z2409⟩,⟨Z3418,(R Z7258 u95 95),Z3418,Z3418⟩⟩,⟨⟨(R u71 Z733 71),(R Z4781 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1726 36),Z5438,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2629,Z6793,Z2629,Z2629⟩,⟨Z3735,Z7558,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4042 u76 76),Z7809,(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4950,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u71 Z2019 71),Z5783,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2874,Z6913,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z369 71),Z4296,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),Z5212,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2215 43),Z6074,(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨(R Z3120 u128 128),(R Z7140 u95 95),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z559,Z4658,Z559,Z559⟩,⟨(R Z1443 u76 76),Z5344,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2453 u107 107),Z6714,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3472,(R Z7358 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z779,(R Z4807 u76 76),Z779,Z779⟩,⟨(R Z1814 u100 100),Z5487,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2697 116),Z6821,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3784,Z7609,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R Z7689 u28 28),(R u65 Z24 65)⟩,⟨(R u1 Z817 1),(R Z4865 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1893 u38 38),Z5614,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2761,(R Z6849 u95 95),Z2761,Z2761⟩⟩,⟨⟨(R u102 Z289 102),Z4103,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1053,Z4990,Z1053,Z1053⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5836,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 Z2945 57),Z7009,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z443,Z4354,Z443,Z443⟩,⟨(R u57 Z1250 57),Z5272,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2261,Z6370,Z2261,Z2261⟩,⟨Z3327,Z7198,Z3327,Z3327⟩⟩,⟨⟨Z654,Z4714,Z654,Z654⟩,⟨(R Z1579 u29 29),Z5394,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u57 Z2509 57),Z6742,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R Z7454 u95 95),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R (R Z7736 u28 28) u95 95),(R u1 Z40 1)⟩,⟨Z883,(R Z4892 u76 76),Z883,Z883⟩,⟨(R u102 Z1957 102),Z5640,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2826,Z6874,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z324 71),Z4214,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u30 Z1093 30),Z5037,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5861,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7048,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z484,Z4459,Z484,Z484⟩,⟨Z1328,Z5296,Z1328,Z1328⟩,⟨(R Z2321 u61 61),Z6514,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3378,Z7240,Z3378,Z3378⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4748 u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1689 65),Z5410,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),Z6772,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3670,Z7518,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,(R Z3988 u76 76),(R Z7767 u28 28),Z88⟩,⟨Z915,Z4934,Z915,Z915⟩,⟨(R u7 Z1990 7),Z5766,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2856,Z6895,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z341 7),Z4263,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z5193,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2198 43),(R Z5990 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u121 Z3048 121),Z7103,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z514,Z4583,Z514,Z514⟩,⟨(R Z1392 u95 95),Z5312,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2429,Z6626,Z2429,Z2429⟩,⟨Z3428,Z7268,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z746 71),(R Z4789 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1744 102),Z5442,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2635 u52 52),Z6799,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3754,(R (R Z7588 u28 28) u95 95),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4055,Z7818,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4958,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2030,Z5787,Z2030,Z2030⟩,⟨Z2878,Z6941,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),Z4300,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),Z5218,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2245 43),(R Z6130 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3231,Z7148,Z3231,Z3231⟩⟩,⟨⟨(R Z570 u28 28),Z4671,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z5348,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨Z2463,Z6719,Z2463,Z2463⟩,⟨Z3493,Z7407,Z3493,Z3493⟩⟩,⟨⟨Z784,(R Z4811 u76 76),Z784,Z784⟩,⟨(R u36 Z1819 36),Z5494,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6826,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3801,Z7623,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R Z7698 u95 95),(R u65 Z28 65)⟩,⟨(R u1 Z827 1),(R Z4877 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1898 102),Z5626,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2770 u125 125),Z6857,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u102 Z293 102),Z4114,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1064 93),Z5016,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z5842,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u121 Z2949 121),Z7016,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z454,Z4366,Z454,Z454⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5276,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6406,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3339,Z7207,Z3339,Z3339⟩⟩,⟨⟨Z663,Z4723,Z663,Z663⟩,⟨Z1614,Z5398,Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z6748,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,Z7465,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3895 u76 76),(R Z7744 u28 28),(R u1 Z44 1)⟩,⟨(R Z888 u20 20),(R Z4900 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1966 102),Z5645,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2830,Z6880,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z329 71),Z4227,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1109,Z5041,Z1109,Z1109⟩,⟨(R (R Z2162 u46 46) u58 58),Z5866,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),Z7074,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4466,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1340 u94 94),Z5300,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6542 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3385,(R (R Z7248 u28 28) u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R Z4769 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z5414,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6780,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3708,Z7539,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4018 u76 76),(R Z7778 u95 95),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),Z4939,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1996 7),Z5771,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2863,Z6900,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z361 71),Z4281,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),Z5201,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2206 43),Z6006,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨(R Z3069 u107 107),Z7124,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z545 u107 107),Z4631,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1424,Z5320,Z1424,Z1424⟩,⟨Z2437,Z6642,Z2437,Z2437⟩,⟨Z3443,Z7273,Z3443,Z3443⟩⟩,⟨⟨Z761,(R Z4794 u76 76),Z761,Z761⟩,⟨Z1758,Z5468,Z1758,Z1758⟩,⟨(R u116 Z2642 116),Z6807,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3760,(R Z7592 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4062,Z7823,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1010 84),Z4962,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u36 Z2047 36),Z5820,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2901 u52 52) u54 54),Z6955,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u1 Z401 1),Z4307,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1217,Z5237,Z1217,Z1217⟩,⟨(R u43 Z2249 43),Z6154,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3254,Z7154,Z3254,Z3254⟩⟩,⟨⟨(R Z620 u29 29),Z4683,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5374,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6725,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3501,Z7420,Z3501,Z3501⟩⟩,⟨⟨Z798,(R Z4831 u76 76),Z798,Z798⟩,⟨(R u36 Z1825 36),Z5498,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2731,Z6833,Z2731,Z2731⟩,⟨Z3808,Z7636,Z3808,Z3808⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33425 ok33425)
