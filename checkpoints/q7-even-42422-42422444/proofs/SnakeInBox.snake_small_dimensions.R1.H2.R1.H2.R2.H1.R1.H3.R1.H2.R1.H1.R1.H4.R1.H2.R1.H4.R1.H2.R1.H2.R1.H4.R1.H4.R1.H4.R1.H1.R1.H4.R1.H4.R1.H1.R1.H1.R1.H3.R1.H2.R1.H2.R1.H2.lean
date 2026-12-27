import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s25420 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981901273039798283) (lf 90117) (lf 90117)) (node (lf 828759099600830600) (lf 8634103146174271488052) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 663631) (lf 1130534361105285182) (lf 663631) (lf 663631)) (node (lf 3326217) (lf 6789167522324991524902) (lf 3326217) (lf 3326217))) (node (node (lf 1663115) (lf 954862082686615576) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 8486484160886587736122) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029609626) (lf 6789149491433807593480) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3350935)) (node (node (lf 14161240211) (lf 7822230220953321111580) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 1144034166347350100) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108016365720846502) (lf 7010501415318493364236) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424627)) (node (node (lf 990895282853224588) (lf 1144026467081486380) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8412634141899923931268) (lf 1130504671606538262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2023635) (lf 855766399552307222) (lf 2023635) (lf 2023635)) (lf 918833285130780683))) (node (node (node (lf 1138823) (lf 1035947770123173978) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 918844280247222326) (lf 102816082665643) (lf 102816082665643)) (node (lf 1513254010252492816) (lf 6051162634893771505672) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3227927) (lf 882796793409601574) (lf 3227927) (lf 3227927))) (node (node (lf 6346382602072256233604) (lf 1026922976333217816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691405347) (lf 1117004871196311624) (lf 3691405347) (lf 3691405347)) (node (lf 12913148743045081579550) (lf 7453277314084833198088) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3375437)) (node (node (lf 10256777031044749778962) (lf 1144024266984456220) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 140200551866543) (lf 8634112172065223917654) (lf 140200551866543) (lf 140200551866543)) (node (lf 9224435015574619766954) (lf 792710507210866700) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 94567328481304)) (node (node (lf 10805805200) (lf 8634112148975479734316) (lf 10805805200) (lf 10805805200)) (node (lf 5436416009) (lf 1130494776672829472) (lf 5436416009) (lf 5436416009)) (node (lf 7986667575) (lf 6494019610548032061466) (lf 7986667575) (lf 7986667575)) (lf 116553870131211))) (node (node (node (lf 106501) (lf 1053968763756265483) (lf 106501) (lf 106501)) (node (lf 1351104630041640972) (lf 981902372551442486) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916741) (lf 7010438362724686807048) (lf 14295916741) (lf 14295916741)) (node (lf 3244321) (lf 882802289357127728) (lf 3244321) (lf 3244321))) (node (node (lf 1433739) (lf 139651667558424) (lf 1433739) (lf 1433739)) (node (lf 1098979476296319140) (lf 8486529204579442917448) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 7181492323) (lf 882780300735184904) (lf 7181492323) (lf 7181492323)) (lf 3359063)) (node (node (lf 32437673631771) (lf 1117018062383251484) (lf 32437673631771) (lf 32437673631771)) (node (lf 13624713411) (lf 1117021365884239974) (lf 13624713411) (lf 13624713411)) (node (lf 17114718443) (lf 999876090070286348) (lf 17114718443) (lf 17114718443)) (lf 810733698323546123)) (node (node (lf 10773348923200854310916) (lf 7822320306140008218676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416455883) (lf 1130496976098770982) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056381) (lf 7231979448788838760480) (lf 2056381) (lf 2056381)) (lf 1035930175722176523))) (node (node (node (lf 40133852274697) (lf 981870486713761816) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719403) (lf 7822320309438543102010) (lf 3288719403) (lf 3288719403)) (node (lf 2040009) (lf 693629116385280008) (lf 2040009) (lf 2040009)) (node (lf 3326257) (lf 999900279326097464) (lf 3326257) (lf 3326257))) (node (node (lf 5436219409) (lf 136354072313880) (lf 5436219409) (lf 5436219409)) (node (lf 3825655833) (lf 1144031966787190860) (lf 3825655833) (lf 3825655833)) (node (lf 1603338648727093284) (lf 6125012663782550487052) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3424613)) (node (node (lf 1286173) (lf 136350985011244) (lf 1286173) (lf 1286173)) (node (lf 117111478853827) (lf 1130534357481406472) (lf 117111478853827) (lf 117111478853827)) (node (lf 1949932) (lf 747680006884605974) (lf 1949932) (lf 1949932)) (lf 918828887084204043)) (node (node (lf 1324114369164197927) (lf 8043735278220454035508) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 44535388872717) (lf 138000118644778) (lf 44535388872717) (lf 44535388872717)) (node (lf 3162371) (lf 7010555471708161441828) (lf 3162371) (lf 3162371)) (lf 1053952273296474184)))) (node (node (node (node (lf 155659) (lf 1053958870097805396) (lf 155659) (lf 155659)) (node (lf 101166882275464) (lf 1117019163505508404) (lf 101166882275464) (lf 101166882275464)) (node (lf 6375989323) (lf 138002265931850) (lf 6375989323) (lf 6375989323)) (node (lf 3260685) (lf 6789194543922755797030) (lf 3260685) (lf 3260685))) (node (node (lf 42333143932933) (lf 1035926877187244056) (lf 42333143932933) (lf 42333143932933)) (node (lf 1450033) (lf 1144039662160740410) (lf 1450033) (lf 1450033)) (node (lf 14832853197) (lf 747672310303211528) (lf 14832853197) (lf 14832853197)) (lf 3195205)) (node (node (lf 5704687635) (lf 8633886960198017777692) (lf 5704687635) (lf 5704687635)) (node (lf 9224218816401005428890) (lf 1144039663905570900) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1925227) (lf 6789149493632830849036) (lf 1925227) (lf 1925227)) (lf 3252619)) (node (node (lf 6375612447) (lf 1117009267363840044) (lf 6375612447) (lf 6375612447)) (node (lf 6912860233) (lf 1130525562327777302) (lf 6912860233) (lf 6912860233)) (node (lf 2056371) (lf 8781559988681230073878) (lf 2056371) (lf 2056371)) (lf 981883683873701940))) (node (node (node (lf 1204363) (lf 1053962168901124186) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 1053952271081603126) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107619411) (lf 7010393326728413020168) (lf 6107619411) (lf 6107619411)) (node (lf 3424537) (lf 7010555475006696325162) (lf 3424537) (lf 3424537))) (node (node (lf 7527046286980775231620) (lf 918844280247222296) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 8412670170690432434248) (lf 12148170899) (lf 12148170899)) (node (lf 14967038159) (lf 7010591485112017682440) (lf 14967038159) (lf 14967038159)) (lf 3539277)) (node (node (lf 14362534022) (lf 8043735265026314502172) (lf 14362534022) (lf 14362534022)) (node (lf 17047216302) (lf 139654621478998) (lf 17047216302) (lf 17047216302)) (node (lf 15906726093) (lf 828739304229896204) (lf 15906726093) (lf 15906726093)) (lf 109960223064088)) (node (node (lf 2886000675) (lf 139654621134892) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 137999447359520) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114783975) (lf 828746999200677914) (lf 17114783975) (lf 17114783975)) (lf 126453166161974))) (node (node (node (lf 565253) (lf 136354878021734) (lf 565253) (lf 565253)) (node (lf 97318390292621) (lf 1053962166686400566) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376054807) (lf 8191029983444245594120) (lf 6376054807) (lf 6376054807)) (node (lf 3309861) (lf 7453340390867895566392) (lf 3309861) (lf 3309861))) (node (node (lf 1695919) (lf 1035944469373550616) (lf 1695919) (lf 1695919)) (node (lf 34638441930775) (lf 8634112164368642523208) (lf 34638441930775) (lf 34638441930775)) (node (lf 15369789635) (lf 909801898499457032) (lf 15369789635) (lf 15369789635)) (lf 3440987)) (node (node (lf 85231410240267290920763402) (lf 1117021360918183964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 1130485978969063432) (lf 15235375299) (lf 15235375299)) (node (lf 16040911055) (lf 6789122477532624715798) (lf 16040911055) (lf 16040911055)) (lf 981870486713761803)) (node (node (lf 12148121765) (lf 8486403092794760036404) (lf 12148121765) (lf 12148121765)) (node (lf 129207314784459) (lf 1130511269750145062) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941725) (lf 882793494874718240) (lf 1941725) (lf 1941725)) (lf 136351925231674))) (node (node (node (lf 1188989885655154697) (lf 139648445939736) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 3154468903) (lf 8486403096093294919738) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224275530) (lf 720650712538939400) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3506485) (lf 882809987549134910) (lf 3506485) (lf 3506485))) (node (node (lf 10805715081) (lf 1053968763756265496) (lf 10805715081) (lf 10805715081)) (node (lf 1531963) (lf 1117018065604477004) (lf 1531963) (lf 1531963)) (node (lf 9003074083391570215076) (lf 7231817308207136849932) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178857)) (node (node (lf 2214830093) (lf 1144016571476688940) (lf 2214830093) (lf 2214830093)) (node (lf 125908377182403) (lf 1103475376589717516) (lf 125908377182403) (lf 125908377182403)) (node (lf 1933488) (lf 7453250300183650320406) (lf 1933488) (lf 1933488)) (lf 1026915282369413164)) (node (node (lf 15503581351) (lf 1117009267900710964) (lf 15503581351) (lf 15503581351)) (node (lf 130305886871749) (lf 138000521101360) (lf 130305886871749) (lf 130305886871749)) (node (lf 3252619) (lf 7231952429390097743908) (lf 3252619) (lf 3252619)) (lf 139651399606344)))) (node (node (node (node (lf 548883) (lf 136353670062164) (lf 548883) (lf 548883)) (node (lf 58826892337187) (lf 900822184887795766) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449862223) (lf 138003608223824) (lf 7449862223) (lf 7449862223)) (node (lf 3211535) (lf 828753596270444582) (lf 3211535) (lf 3211535))) (node (node (lf 81000834017446539126980612) (lf 109955995058200) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 1117021362931449914) (lf 11879686289) (lf 11879686289)) (node (lf 1810589) (lf 6494019600652427411464) (lf 1810589) (lf 1810589)) (lf 3211591)) (node (node (lf 5704687641) (lf 954848888547098652) (lf 5704687641) (lf 5704687641)) (node (lf 12685107357) (lf 1144042962440503380) (lf 12685107357) (lf 12685107357)) (node (lf 1630363545428901930) (lf 7010528436916257636364) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3416479)) (node (node (lf 4228112407) (lf 8486466138791496826924) (lf 4228112407) (lf 4228112407)) (node (lf 1468229558850879554) (lf 1130496975293464602) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 9224480056518695862450) (lf 6493974574551758274586) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1053941277911760948))) (node (node (node (lf 1597587) (lf 139652607598682) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 963882476215304246) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698602707) (lf 630578721601978376) (lf 14698602707) (lf 14698602707)) (node (lf 3326235) (lf 8781478934883053535274) (lf 3326235) (lf 3326235))) (node (node (lf 385035) (lf 1026930672914726936) (lf 385035) (lf 385035)) (node (lf 1482805) (lf 1144030867007111240) (lf 1482805) (lf 1482805)) (node (lf 1144036915530088654) (lf 8781478916191355863048) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3260753)) (node (node (lf 18143619768329) (lf 1117009266290098204) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228259873) (lf 1144040763819868250) (lf 4228259873) (lf 4228259873)) (node (lf 1941677) (lf 855760901994168332) (lf 1941677) (lf 1941677)) (lf 117656804573208)) (node (node (lf 11476983971) (lf 1053941275965177908) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1103483074781839396) (lf 1663051) (lf 1663051)) (node (lf 16712130745) (lf 882790196339834906) (lf 16712130745) (lf 16712130745)) (lf 17046790198))) (node (node (node (lf 13221568645) (lf 136355146186763) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 139653278367798) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761493) (lf 6051225685288554807304) (lf 1761493) (lf 1761493)) (node (lf 3309863) (lf 7453367412465659838520) (lf 3309863) (lf 3309863))) (node (node (lf 2214731789) (lf 981902372551442456) (lf 2214731789) (lf 2214731789)) (node (lf 93694038668630720082395158) (lf 7896161338824648720460) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15772442819) (lf 5682272791614206427148) (lf 15772442819) (lf 15772442819)) (lf 3162463)) (node (node (lf 120407060603027) (lf 7527082324569524437036) (lf 120407060603027) (lf 120407060603027)) (node (lf 55530505183301) (lf 1130496974085505032) (lf 55530505183301) (lf 55530505183301)) (node (lf 140203773485287) (lf 6272631657866327261206) (lf 140203773485287) (lf 140203773485287)) (lf 136349911056395)) (node (node (lf 15369412773) (lf 7822338320538517733428) (lf 15369412773) (lf 15369412773)) (node (lf 8634004080183119200394) (lf 1130534359494672422) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140204310388959) (lf 6789149506826970382372) (lf 140204310388959) (lf 140204310388959)) (lf 954873081225707592))) (node (node (node (lf 1138699) (lf 954857684640038936) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 8043699252721969889338) (lf 7449468967) (lf 7449468967)) (node (lf 12765570287405265141786) (lf 6272631650169745866760) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3424567) (lf 909834883848290372) (lf 3424567) (lf 3424567))) (node (node (lf 1204243) (lf 139653681070104) (lf 1204243) (lf 1204243)) (node (lf 1414164371814629402) (lf 8412679184486756958292) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61029942616103) (lf 6493974566855176880140) (lf 61029942616103) (lf 61029942616103)) (lf 3457387)) (node (node (lf 103914386186381) (lf 8412616112101741101100) (lf 103914386186381) (lf 103914386186381)) (node (lf 117111478853765) (lf 137998105182220) (lf 117111478853765) (lf 117111478853765)) (node (lf 1666396739890462770) (lf 7453313350578433622038) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 136350985674796)) (node (node (lf 11208532105) (lf 8634040095779488186420) (lf 11208532105) (lf 11208532105)) (node (lf 130305886822541) (lf 138001057972280) (lf 130305886822541) (lf 130305886822541)) (node (lf 3416479) (lf 8781478931584518651940) (lf 3416479) (lf 3416479)) (lf 1026932871938015243)))) (node (node (node (node (lf 1138821) (lf 1035945571368353878) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 1035930175722176566) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130856783569098) (lf 138004682096744) (lf 130856783569098) (lf 130856783569098)) (node (lf 3178773) (lf 7231979452087373643814) (lf 3178773) (lf 3178773))) (node (node (lf 112709673787525) (lf 16643440664) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466419) (lf 8043699260418551283784) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 7453250292487068925960) (lf 1826911) (lf 1826911)) (lf 3342663)) (node (node (lf 30238247673875) (lf 7527172387765978988572) (lf 30238247673875) (lf 30238247673875)) (node (lf 851282596235411612) (lf 1144034166481567830) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 131407411765419) (lf 765688909446594572) (lf 131407411765419) (lf 131407411765419)) (lf 16644104203)) (node (node (lf 2214846489) (lf 1117012565898772524) (lf 2214846489) (lf 2214846489)) (node (lf 5436416069) (lf 137999044706330) (lf 5436416069) (lf 5436416069)) (node (lf 2007221) (lf 720660608143589402) (lf 2007221) (lf 2007221)) (lf 136351521865739))) (node (node (node (lf 872488965) (lf 136354743484427) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 981901273039798326) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 6124994647185017716744) (lf 14698569875) (lf 14698569875)) (node (lf 3490077) (lf 882798990822244394) (lf 3490077) (lf 3490077))) (node (node (lf 1187979) (lf 139651399090200) (lf 1187979) (lf 1187979)) (node (lf 103915996995749) (lf 8412697192288196706376) (lf 103915996995749) (lf 103915996995749)) (node (lf 14899970208) (lf 855758702970912776) (lf 14899970208) (lf 14899970208)) (lf 3424597)) (node (node (lf 3825475609) (lf 1117010365801742364) (lf 3825475609) (lf 3825475609)) (node (lf 1597507) (lf 1117019166726733924) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 909804095912099852) (lf 1957999) (lf 1957999)) (lf 16644104216)) (node (node (lf 8338730055520019054755) (lf 8043618184630142189620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 137999715794980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056411) (lf 747685506053357600) (lf 2056411) (lf 2056411)) (lf 954865384912748602))) (node (node (node (lf 1122439) (lf 17047683211) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486540) (lf 136355146186806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16711868617) (lf 7231817306008113594376) (lf 16711868617) (lf 16711868617)) (node (lf 3457325) (lf 909828286778523704) (lf 3457325) (lf 3457325))) (node (node (lf 3288473609) (lf 136353803845656) (lf 3288473609) (lf 3288473609)) (node (lf 93696104730989123407757334) (lf 1144030867275546700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 57731139018789) (lf 6493929530858903093260) (lf 57731139018789) (lf 57731139018789)) (lf 3318163)) (node (node (lf 981870491076804746) (lf 1116991675177533484) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 97926090784102505085681668) (lf 1130514566271811592) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140203773485231) (lf 738672809240461334) (lf 140203773485231) (lf 140203773485231)) (lf 94567328563244)) (node (node (lf 8412526040113556504708) (lf 8633995059783214399540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 1130511270018580522) (lf 1679437) (lf 1679437)) (node (lf 1148555360443678942) (lf 7231889378995314442276) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 1026930675532202056))) (node (node (node (lf 614411) (lf 136350984929304) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 1144030866067587130) (lf 12819243183) (lf 12819243183)) (node (lf 122610245001371) (lf 8191093033839028895752) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440955) (lf 111057654382666) (lf 3440955) (lf 3440955))) (node (node (lf 10403111059) (lf 8633850931400998748188) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559979) (lf 1144031967324061780) (lf 105016045559979) (lf 105016045559979)) (node (lf 1108016365720846502) (lf 7453205258689818394636) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3309935)) (node (node (lf 990879889489084556) (lf 7896125292435443646508) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311429) (lf 1130491477466808342) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007251) (lf 7231979443291280621590) (lf 2007251) (lf 2007251)) (lf 98965106638900)) (node (node (lf 12416589989) (lf 8486484157588052852788) (lf 12416589989) (lf 12416589989)) (node (lf 1062970472097464460) (lf 1130514569895690302) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3211529) (lf 882795693897973796) (lf 3211529) (lf 3211529)) (lf 136353133158476))))) (node (node (node (node (node (lf 155653) (lf 1026937269984591883) (lf 155653) (lf 155653)) (node (lf 101166882275492) (lf 1117018063993864244) (lf 101166882275492) (lf 101166882275492)) (node (lf 6376005711) (lf 138001863278660) (lf 6376005711) (lf 6376005711)) (node (lf 3178765) (lf 7010528451209908797478) (lf 3178765) (lf 3178765))) (node (node (lf 1155085) (lf 963869282075574296) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 1117012566838296634) (lf 12819226791) (lf 12819226791)) (node (lf 9224362949183415074970) (lf 7010510420318724866056) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522881)) (node (node (lf 945853788618670227) (lf 8043591149838238384156) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9224227824150620029098) (lf 8486529211176512684116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 57731273498697) (lf 7231862344203410636812) (lf 57731273498697) (lf 57731273498697)) (lf 3473779)) (node (node (lf 2214846491) (lf 7896161321232462676012) (lf 2214846491) (lf 2214846491)) (node (lf 8412670170696942895236) (lf 1130507970141470742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2023603) (lf 882787995705966614) (lf 2023603) (lf 2023603)) (lf 918833289358835764))) (node (node (node (lf 1204359) (lf 1035947767908483083) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 954873077803057206) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728595) (lf 6124949611188743929864) (lf 1728595) (lf 1728595)) (node (lf 3277079) (lf 909818391173873702) (lf 3277079) (lf 3277079))) (node (node (lf 7526974222789667537028) (lf 1053944574500093976) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959840787) (lf 1144026468960534600) (lf 3959840787) (lf 3959840787)) (node (lf 14967070935) (lf 792708306576998408) (lf 14967070935) (lf 14967070935)) (lf 3440973)) (node (node (lf 10256777044239291965458) (lf 8633995046589074866204) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12819316910) (lf 1144040763551432790) (lf 12819316910) (lf 12819316910)) (node (lf 9224444022773874507946) (lf 7010591487311040937996) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 98965375057944)) (node (node (lf 1335331) (lf 1117019162968637484) (lf 1335331) (lf 1335331)) (node (lf 7047028745) (lf 1130496975696117792) (lf 7047028745) (lf 7047028745)) (node (lf 17114800375) (lf 7231889373497756303386) (lf 17114800375) (lf 17114800375)) (lf 117656804573238))) (node (node (node (lf 2483134469) (lf 1053968765970890854) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510409228) (lf 1035945568885194806) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14832804037) (lf 7231799291609604079624) (lf 14832804037) (lf 14832804037)) (node (lf 3277089) (lf 882802290967740464) (lf 3277089) (lf 3277089))) (node (node (lf 1695883) (lf 963886874261880856) (lf 1695883) (lf 1695883)) (node (lf 1098981675319574692) (lf 8634103157169387765832) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6913024035) (lf 8781532959386884407304) (lf 6913024035) (lf 6913024035)) (lf 3408215)) (node (node (lf 50031738724379) (lf 1144039660147474460) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 139654621610086) (lf 14161584323) (lf 14161584323)) (node (lf 16040943823) (lf 7010456384819777716246) (lf 16040943823) (lf 16040943823)) (lf 810733704162213916)) (node (node (lf 12148056227) (lf 7896107282434980642868) (lf 12148056227) (lf 12148056227)) (node (lf 129206509478091) (lf 1103483074916057126) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007277) (lf 855771895499833376) (lf 2007277) (lf 2007277)) (lf 1035930178205564986))) (node (node (node (lf 1188963496839159812) (lf 1026906483658555416) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 3288719399) (lf 7896107285733515526202) (lf 3288719399) (lf 3288719399)) (node (lf 136353804878024) (lf 6125039683181291503624) (lf 136353804878024) (lf 136353804878024)) (node (lf 3375413) (lf 8781650079365475319864) (lf 3375413) (lf 3375413))) (node (node (lf 9731940489) (lf 139652607197208) (lf 9731940489) (lf 9731940489)) (node (lf 3825639449) (lf 8486484170782192386124) (lf 3825639449) (lf 3825639449)) (node (lf 125909316706469) (lf 6272586616372495335436) (lf 125909316706469) (lf 125909316706469)) (lf 3457381)) (node (node (lf 2214830107) (lf 139649519894572) (lf 2214830107) (lf 2214830107)) (node (lf 125907571876035) (lf 1130485979237498892) (lf 125907571876035) (lf 125907571876035)) (node (lf 15973843120) (lf 747680008495218710) (lf 15973843120) (lf 15973843120)) (lf 954857684640038923)) (node (node (lf 10847144912193109418018) (lf 8412670159695316156468) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1495239061920104516) (lf 1130534359763107882) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3187075) (lf 7453277329477995986980) (lf 3187075) (lf 3187075)) (lf 136352864723016)))) (node (node (node (node (lf 286731) (lf 1053958868151468043) (lf 286731) (lf 286731)) (node (lf 101166882259080) (lf 1117021362528796724) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449731147) (lf 1130525565817438282) (lf 7449731147) (lf 7449731147)) (node (lf 3293453) (lf 7010591501604692099110) (lf 3293453) (lf 3293453))) (node (node (lf 42334217805837) (lf 1053941275965161496) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369121227842879504) (lf 8634112156672061128762) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14832853149) (lf 8191102041038283653128) (lf 14832853149) (lf 14832853149)) (lf 3227973)) (node (node (lf 3557007385) (lf 1116991674103791644) (lf 3557007385) (lf 3557007385)) (node (lf 9224227823600260169882) (lf 1117019165652992084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 61030076604459) (lf 7010510422517748121612) (lf 61030076604459) (lf 61030076604459)) (lf 3449251)) (node (node (lf 2080595991) (lf 1144030865128063020) (lf 2080595991) (lf 2080595991)) (node (lf 6912925769) (lf 1130534358420930582) (lf 6912925769) (lf 6912925769)) (node (lf 1859795) (lf 82470352060438) (lf 1859795) (lf 1859795)) (lf 981883680853491723))) (node (node (node (lf 1335435) (lf 136354072682586) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 136352864206902) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698586323) (lf 7453115184498247565320) (lf 14698586323) (lf 14698586323)) (node (lf 3162395) (lf 7453277332776530870314) (lf 3162395) (lf 3162395))) (node (node (lf 139275) (lf 954873077803057176) (lf 139275) (lf 139275)) (node (lf 12550824099) (lf 8486457146985404858440) (lf 12550824099) (lf 12550824099)) (node (lf 17114587351) (lf 7453313342881852227592) (lf 17114587351) (lf 17114587351)) (lf 3178833)) (node (node (lf 2214797335) (lf 8412670146501176623132) (lf 2214797335) (lf 2214797335)) (node (lf 139650796044462) (lf 1117018066544001114) (lf 139650796044462) (lf 139650796044462)) (node (lf 15906726061) (lf 8781478918390379118604) (lf 15906726061) (lf 15906726061)) (lf 109960491499544)) (node (node (lf 11208532131) (lf 900818886352879668) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874249) (lf 1130525562998865952) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114783959) (lf 828747000811290650) (lf 17114783959) (lf 17114783959)) (lf 128651921014838))) (node (node (node (lf 4630814725) (lf 139653412601867) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 136354072313910) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104422856248672278) (lf 675614717875765256) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162407) (lf 855785089639366712) (lf 3162407) (lf 3162407))) (node (node (lf 927837190414745734) (lf 1053958868151468056) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 31339772698647) (lf 1117019164847685704) (lf 31339772698647) (lf 31339772698647)) (node (lf 15369789603) (lf 999873890375827464) (lf 15369789603) (lf 15369789603)) (lf 3473755)) (node (node (lf 85232590831888008332066826) (lf 1144042958682406940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1017928978064244931) (lf 1130488177992351752) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16040911023) (lf 7010483406417541988374) (lf 16040911023) (lf 16040911023)) (lf 1035913685262712860)) (node (node (lf 11611185285) (lf 8633977045384704884788) (lf 11611185285) (lf 11611185285)) (node (lf 129207314800843) (lf 1130514568285077542) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941693) (lf 909815092638990368) (lf 1941693) (lf 1941693)) (lf 139650460115002))) (node (node (node (lf 9731907717) (lf 94561624227864) (lf 9731907717) (lf 9731907717)) (node (lf 4228243499) (lf 8633977048683239768122) (lf 4228243499) (lf 4228243499)) (node (lf 1558297154224275482) (lf 720650714149552136) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522869) (lf 104460584615998) (lf 3522869) (lf 3522869))) (node (node (lf 11879456905) (lf 136354877718552) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 1117019165116121164) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099008066820014244) (lf 7453178237092054122508) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342697)) (node (node (lf 1279039888305635340) (lf 7527172396562072010796) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907840344261) (lf 1130496974353940492) (lf 125907840344261) (lf 125907840344261)) (node (lf 974899) (lf 765694407004733462) (lf 974899) (lf 974899)) (lf 1035922479140667403)) (node (node (lf 1035923583015338118) (lf 1144030865664933940) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1130525564072607792) (lf 112713566560397) (lf 112713566560397)) (node (lf 3293443) (lf 7453313358275015016484) (lf 3293443) (lf 3293443)) (lf 954875280248963148)))) (node (node (node (node (lf 548899) (lf 139652204494859) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 918836583665713206) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 16845176912) (lf 14966972619) (lf 14966972619)) (node (lf 3244303) (lf 8191183122324250886182) (lf 3244303) (lf 3244303))) (node (node (lf 81000834017453136398098442) (lf 119852807667736) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1450157) (lf 1144042960695672890) (lf 1450157) (lf 1450157)) (node (lf 14832804045) (lf 6789167505832317108232) (lf 14832804045) (lf 14832804045)) (lf 3227975)) (node (node (lf 5704687645) (lf 1053928081825644572) (lf 5704687645) (lf 5704687645)) (node (lf 12685058221) (lf 139654621462612) (lf 12685058221) (lf 12685058221)) (node (lf 1630361895557480490) (lf 7231889365801174908940) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3383707)) (node (node (lf 6375596055) (lf 1117010366875484204) (lf 6375596055) (lf 6375596055)) (node (lf 1468229559387799624) (lf 1130504671874973722) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 2040053) (lf 6789122479731647971354) (lf 2040053) (lf 2040053)) (lf 1053941275965161483))) (node (node (node (lf 1597603) (lf 1035953265466703883) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 136353132675126) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 8781280757807751200776) (lf 14430134467) (lf 14430134467)) (node (lf 3375389) (lf 7231979454286396899370) (lf 3375389) (lf 3375389))) (node (node (lf 647179) (lf 1035937872303685656) (lf 647179) (lf 647179)) (node (lf 3825639461) (lf 8043744296414825070664) (lf 3825639461) (lf 3825639461)) (node (lf 1827037) (lf 7231979435594699227144) (lf 1827037) (lf 1827037)) (lf 3293521)) (node (node (lf 31338296188951) (lf 1144030864054321180) (lf 31338296188951) (lf 31338296188951)) (node (lf 516145) (lf 1117021365078933594) (lf 516145) (lf 516145)) (node (lf 15906676941) (lf 7453367388276404027404) (lf 15906676941) (lf 15906676941)) (lf 125351036649483)) (node (node (lf 12013854883) (lf 136351521882164) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 1130507971080994852) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905708437688) (lf 84669375315994) (lf 136905708437688) (lf 136905708437688)) (lf 900822189384204346))) (node (node (node (lf 11074117765) (lf 136355146457194) (lf 11074117765) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 1053968763756265526) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16711868629) (lf 6125012661583527231496) (lf 16711868629) (lf 16711868629)) (node (lf 3195179) (lf 882806687403638840) (lf 3195179) (lf 3195179))) (node (node (lf 3288473613) (lf 1026938369496236056) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855654) (lf 8043735291414593568844) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15772442787) (lf 5903633720499123699724) (lf 15772442787) (lf 15772442787)) (lf 3211615)) (node (node (lf 120409073885339) (lf 7822230229749414133804) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042054213) (lf 1103483072902791176) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407411994831) (lf 6493992586751244533782) (lf 131407411994831) (lf 131407411994831)) (lf 136349911965724)) (node (node (lf 15369281669) (lf 7896125296833490157620) (lf 15369281669) (lf 15369281669)) (node (lf 8634058124478226456714) (lf 1130500274902138922) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140204310388927) (lf 7010510435711887654948) (lf 140204310388927) (lf 140204310388927)) (lf 954873081494143048))) (node (node (node (lf 106507) (lf 963864884028997656) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 1117004870256787514) (lf 7449600047) (lf 7449600047)) (node (lf 121510733373595) (lf 6493992579054663139336) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522871) (lf 999906875724660804) (lf 3522871) (lf 3522871))) (node (node (lf 188435) (lf 17047683096) (lf 188435) (lf 188435)) (node (lf 1414164371814563866) (lf 8486466160781729382484) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7047274535) (lf 6789122472035066576908) (lf 7047274535) (lf 7047274535)) (lf 3506539)) (node (node (lf 103914654638221) (lf 1117002670293975084) (lf 103914654638221) (lf 103914654638221)) (node (lf 125907571875973) (lf 1130525561656688652) (lf 125907571875973) (lf 125907571875973)) (node (lf 2023669) (lf 828744800177422358) (lf 2023669) (lf 2023669)) (lf 136350984929291)) (node (node (lf 12416589991) (lf 1117010367412355124) (lf 12416589991) (lf 12416589991)) (node (lf 1062970472097464516) (lf 1130525564609478712) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 3547567) (lf 7231979450987862016036) (lf 3547567) (lf 3547567)) (lf 1035940073541779532)))) (node (node (node (node (lf 1204357) (lf 136353804247126) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 1053944574500094006) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396576851988690042896) (lf 5534653800828964536328) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3195157) (lf 7453340380972290916390) (lf 3195157) (lf 3195157))) (node (node (lf 112710479126669) (lf 17046093848) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691421747) (lf 8412634141893413404744) (lf 3691421747) (lf 3691421747)) (node (lf 12913148743045081579550) (lf 8191120055436793167880) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3195211)) (node (node (lf 30238650343447) (lf 7822320292945868685340) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564735) (lf 8486529212276024311894) (lf 1564735) (lf 1564735)) (node (lf 9224444023324234498250) (lf 8781415867995595816972) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 85763786211339)) (node (node (lf 2214830105) (lf 1144034163662995500) (lf 2214830105) (lf 2214830105)) (node (lf 7047028805) (lf 1130525562596212762) (lf 7047028805) (lf 7047028805)) (node (lf 2023543) (lf 6272631660065350516762) (lf 2023543) (lf 2023543)) (lf 136351522578484))) (node (node (node (lf 73733) (lf 136354743804004) (lf 73733) (lf 73733)) (node (lf 26941055082509) (lf 1053958868151468086) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 6272568599774962565128) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3522845) (lf 909820588586516522) (lf 3522845) (lf 3522845))) (node (node (lf 1187975) (lf 963882476215304216) (lf 1187975) (lf 1187975)) (node (lf 103916265447589) (lf 8486484168583169130568) (lf 103916265447589) (lf 103916265447589)) (node (lf 1859683) (lf 7453367386077380771848) (lf 1859683) (lf 1859683)) (lf 3473749)) (node (node (lf 3825410057) (lf 1144031963565965340) (lf 3825410057) (lf 3825410057)) (node (lf 565315) (lf 1144040764490956900) (lf 565315) (lf 565315)) (node (lf 13503516619794991923246) (lf 909804097522712588) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 16643194891)) (node (node (lf 1351717) (lf 1116994974249336884) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 1130525563267301412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056379) (lf 7453250305681208459296) (lf 2056379) (lf 2056379)) (lf 981886982677020730))) (node (node (node (lf 1237127) (lf 774704900767711256) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 139653681070134) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1745097) (lf 7453178234893030866952) (lf 1745097) (lf 1745097)) (node (lf 3506477) (lf 8781560007372927746104) (lf 3506477) (lf 3506477))) (node (node (lf 5435957257) (lf 1026940568519524376) (lf 5435957257) (lf 5435957257)) (node (lf 1515577) (lf 8043744298613848326220) (lf 1515577) (lf 1515577)) (node (lf 1603338648727339076) (lf 7010438364923710062604) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3342687)) (node (node (lf 981886983818403978) (lf 1144013272941756460) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 97926681079912863791333380) (lf 137997836746760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140203773452495) (lf 6789149499130388987926) (lf 140203773452495) (lf 140203773452495)) (lf 837764092583575563)) (node (node (lf 56628540137507) (lf 1117004869854134324) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388921925) (lf 1130514568553513002) (lf 44535388921925) (lf 44535388921925)) (node (lf 1148555360443678910) (lf 7453250307880231714852) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 1035937874786959432))) (node (node (node (lf 1155211) (lf 139649519812632) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 8486466146488078221370) (lf 16040468655) (lf 16040468655)) (node (lf 120410684874907) (lf 738665112659066888) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473723) (lf 999910174930747466) (lf 3473723) (lf 3473723))) (node (node (lf 12013723795) (lf 1116987276057215004) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559963) (lf 8412697198885266473044) (lf 105016045559963) (lf 105016045559963)) (node (lf 130857387704486) (lf 720652911562194956) (lf 130857387704486) (lf 130857387704486)) (lf 3482023)) (node (node (lf 990895282853224602) (lf 8412634126500250615852) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 125908377182341) (lf 1130494776001740822) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007219) (lf 7453340372176197894166) (lf 2007219) (lf 2007219)) (lf 900818890580885556)) (node (node (lf 11879620745) (lf 8634058110177997701172) (lf 11879620745) (lf 11879620745)) (node (lf 1062970472097415308) (lf 138001460625470) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3227913) (lf 8781532974780047196196) (lf 3227913) (lf 3227913)) (lf 136353132675083))))) (node (node (node (node (node (lf 286725) (lf 1035944471588290644) (lf 286725) (lf 286725)) (node (lf 96768164659336) (lf 1144039661758087220) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449747535) (lf 1130525565414785092) (lf 7449747535) (lf 7449747535)) (node (lf 3195149) (lf 7453250308979743342630) (lf 3195149) (lf 3195149))) (node (node (lf 42333143965709) (lf 981883680853491736) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040452263) (lf 1144034164602519610) (lf 16040452263) (lf 16040452263)) (node (lf 1810651) (lf 7231871349203642138632) (lf 1810651) (lf 1810651)) (lf 3547567)) (node (node (lf 1946361875) (lf 8412526031313100505116) (lf 1946361875) (lf 1946361875)) (node (lf 9224227824150620029082) (lf 8634103163766457532500) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1621353597059760200) (lf 7453223273088327909388) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3506547)) (node (node (lf 2214846487) (lf 8043735273822407524396) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172895966150788) (lf 1130514567211335702) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056419) (lf 882787997316579350) (lf 2056419) (lf 2056419)) (lf 954862082686615563))) (node (node (node (lf 1335431) (lf 1035947770391609434) (lf 1335431) (lf 1335431)) (node (lf 102815948431523) (lf 981894675969933366) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839167571) (lf 6272523563778688778248) (lf 5839167571) (lf 5839167571)) (node (lf 3293463) (lf 8781559997477323096102) (lf 3293463) (lf 3293463))) (node (node (lf 7527046280383705464964) (lf 136351924568088) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550840499) (lf 7896161336625625464904) (lf 12550840499) (lf 12550840499)) (node (lf 14967070927) (lf 792708308187611144) (lf 14967070927) (lf 14967070927)) (lf 3457357)) (node (node (lf 10134634630) (lf 1117004868243521564) (lf 10134634630) (lf 10134634630)) (node (lf 17047216314) (lf 1117021364810498134) (lf 17047216314) (lf 17047216314)) (node (lf 1941739) (lf 7453313345080875483148) (lf 1941739) (lf 1941739)) (lf 9060139032)) (node (node (lf 2617548835) (lf 1117021361991925804) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874309) (lf 1130507970812559392) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712130791) (lf 7453250302382673575962) (lf 16712130791) (lf 16712130791)) (lf 125353386082358))) (node (node (node (lf 4630618117) (lf 136354877988966) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 139652338729014) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098999269653364932) (lf 7453160220494521352200) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3178789) (lf 96764003221552) (lf 3178789) (lf 3178789))) (node (node (lf 1433735) (lf 981901273039798296) (lf 1433735) (lf 1433735)) (node (lf 1098981675520925860) (lf 1117018065336041544) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 15504023779) (lf 909801896888844296) (lf 15504023779) (lf 15504023779)) (lf 3359067)) (node (node (lf 50031738740763) (lf 8634112140179386712092) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235326147) (lf 139654621642858) (lf 15235326147) (lf 15235326147)) (node (lf 16040943791) (lf 8191048005539336503318) (lf 16040943791) (lf 16040943791)) (lf 954848888546885643)) (node (node (lf 15369281699) (lf 8043681235024925491252) (lf 15369281699) (lf 15369281699)) (node (lf 120410282221763) (lf 1130504672680280102) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007261) (lf 855771897110446112) (lf 2007261) (lf 2007261)) (lf 1053944576715079738))) (node (node (node (lf 9740205143287027277828) (lf 1035913683047514136) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 4228259887) (lf 8043681238323460374586) (lf 4228259887) (lf 4228259887)) (node (lf 1794139) (lf 6789122469836043321352) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 1071957873766760504) (lf 3424565) (lf 3424565))) (node (node (lf 10805715085) (lf 136354743484440) (lf 10805715085) (lf 10805715085)) (node (lf 16711622837) (lf 1117012568046256204) (lf 16711622837) (lf 16711622837)) (node (lf 1099008066820260036) (lf 6789095450437302304780) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3506533)) (node (node (lf 18143888236557) (lf 7379535393577343860780) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 1130488178260787212) (lf 117111747289283) (lf 117111747289283)) (node (lf 15973843120) (lf 6494019608349008805910) (lf 15973843120) (lf 15973843120)) (lf 981879285827190828)) (node (node (lf 11745419427) (lf 8486457135990288580660) (lf 11745419427) (lf 11745419427)) (node (lf 1495239061920104460) (lf 1130507971886301232) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3195139) (lf 792723701350400036) (lf 3195139) (lf 3195139)) (lf 136352864206859)))) (node (node (node (node (lf 548875) (lf 136353670029396) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 1144042960293019700) (lf 1400875) (lf 1400875)) (node (lf 778319) (lf 138002266128458) (lf 778319) (lf 778319)) (node (lf 3326221) (lf 7231952430489609371686) (lf 3326221) (lf 3326221))) (node (node (lf 80999653353768227677749252) (lf 136351521865752) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702701) (lf 1117019163908161594) (lf 11879702701) (lf 11879702701)) (node (lf 1810645) (lf 747672311913824264) (lf 1810645) (lf 1810645)) (lf 3342661)) (node (node (lf 5704491033) (lf 1144013271868014620) (lf 5704491033) (lf 5704491033)) (node (lf 12685107381) (lf 1144040763417215060) (lf 12685107381) (lf 12685107381)) (node (lf 1630363545429098570) (lf 7453232280287582666764) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3187075)) (node (node (lf 4228112411) (lf 8043744281021662281772) (lf 4228112411) (lf 4228112411)) (node (lf 6912925763) (lf 1130491477735243802) (lf 6912925763) (lf 6912925763)) (node (lf 1859763) (lf 999881587628425238) (lf 1859763) (lf 1859763)) (lf 1026919677798285323))) (node (node (node (lf 1597579) (lf 136354072313867) (lf 1597579) (lf 1597579)) (node (lf 8633913991695816810634) (lf 139651399090230) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14295916739) (lf 630578719991365640) (lf 14295916739) (lf 14295916739)) (node (lf 3195163) (lf 792726999885283370) (lf 3195163) (lf 3195163))) (node (node (lf 253969) (lf 963880277192015896) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 8634031099575349706824) (lf 12550824083) (lf 12550824083)) (node (lf 17114587343) (lf 828737103596027912) (lf 17114587343) (lf 17114587343)) (lf 3211601)) (node (node (lf 1677910025) (lf 8486457122796149047324) (lf 1677910025) (lf 1677910025)) (node (lf 4228325425) (lf 8634112174264247173210) (lf 4228325425) (lf 4228325425)) (node (lf 1941733) (lf 7231979437793722482700) (lf 1941733) (lf 1941733)) (lf 116553869885451)) (node (node (lf 11476967587) (lf 954862082686631988) (lf 11476967587) (lf 11476967587)) (node (lf 13490495625) (lf 1103473179177041956) (lf 13490495625) (lf 13490495625)) (node (lf 16577781975) (lf 8191210137324945391642) (lf 16577781975) (lf 16577781975)) (lf 16644104246))) (node (node (node (lf 9463472261) (lf 139653412905062) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 139652607197238) (lf 97318390243469) (lf 97318390243469)) (node (lf 14967038103) (lf 8781325793804024987656) (lf 14967038103) (lf 14967038103)) (node (lf 3227943) (lf 8191210153817619808312) (lf 3227943) (lf 3227943))) (node (node (lf 1187857) (lf 136353669611544) (lf 1187857) (lf 1187857)) (node (lf 65424767508503) (lf 1117021363870974024) (lf 65424767508503) (lf 65424767508503)) (node (lf 15772475619) (lf 74773770665992) (lf 15772475619) (lf 15772475619)) (lf 3490139)) (node (node (lf 85232590957989897410068490) (lf 139654621003804) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 1130491476527284232) (lf 1613893) (lf 1613893)) (node (lf 17114718415) (lf 7453205264187376533526) (lf 17114718415) (lf 17114718415)) (lf 1035913683047514123)) (node (node (lf 15369347237) (lf 1117002670830846004) (lf 15369347237) (lf 15369347237)) (node (lf 129207314768067) (lf 137999850012710) (lf 129207314768067) (lf 129207314768067)) (node (lf 1810621) (lf 87967910199328) (lf 1810621) (lf 1810621)) (lf 918844284206678088))) (node (node (node (lf 13490069641) (lf 900814488306286616) (lf 13490069641) (lf 13490069641)) (node (lf 7449468971) (lf 1117002671233499194) (lf 7449468971) (lf 7449468971)) (node (lf 1558297154224209946) (lf 8781370829800298774536) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3359031) (lf 8781650082664010203198) (lf 3359031) (lf 3359031))) (node (node (lf 11879587985) (lf 139653412601880) (lf 11879587985) (lf 11879587985)) (node (lf 32439015923739) (lf 1117021364139409484) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892455) (lf 8191048000041778364428) (lf 1892455) (lf 1892455)) (lf 3359083)) (node (node (lf 88521223397517) (lf 7822320301741961707564) (lf 88521223397517) (lf 88521223397517)) (node (lf 112713432342661) (lf 1130507969470382092) (lf 112713432342661) (lf 112713432342661)) (node (lf 811091) (lf 7010591492808599076886) (lf 811091) (lf 811091)) (lf 1035922481624170540)) (node (node (lf 11879637157) (lf 8043744285419708792884) (lf 11879637157) (lf 11879637157)) (node (lf 121509793849485) (lf 1130507972423172152) (lf 121509793849485) (lf 121509793849485)) (node (lf 3318163) (lf 828752496758816804) (lf 3318163) (lf 3318163)) (lf 981896878281670732)))) (node (node (node (node (lf 9518817198302440800260) (lf 1035945571099918422) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 58827831894059) (lf 963872580610506806) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 138004682096720) (lf 16040714443) (lf 16040714443)) (node (lf 3260687) (lf 828753597881057318) (lf 3260687) (lf 3260687))) (node (node (lf 81000834017453136196747268) (lf 126450682740760) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879686289) (lf 139654621249594) (lf 11879686289) (lf 11879686289)) (node (lf 14832803997) (lf 7010528434717234380808) (lf 14832803997) (lf 14832803997)) (lf 3260743)) (node (node (lf 10182836931263069306884) (lf 136349911269404) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 12685058205) (lf 8486484176279750525014) (lf 12685058205) (lf 12685058205)) (node (lf 131407411962059) (lf 7453250294686092181516) (lf 131407411962059) (lf 131407411962059)) (lf 9059893259)) (node (node (lf 6375858207) (lf 8486484153190006341676) (lf 6375858207) (lf 6375858207)) (node (lf 1468229559387799618) (lf 1130507970409906202) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 2007269) (lf 7010483408616565243930) (lf 2007269) (lf 2007269)) (lf 1053941278180196404))) (node (node (node (lf 7158066364012550996100) (lf 1053967666190827620) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 139651667558454) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 5903633718300100444168) (lf 14430134419) (lf 14430134419)) (node (lf 3440925) (lf 7453340383171314171946) (lf 3440925) (lf 3440925))) (node (node (lf 647215) (lf 1053952271081603096) (lf 647215) (lf 647215)) (node (lf 1387139475112869924) (lf 8412679177889687191624) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1826977) (lf 7453340364479616499720) (lf 1826977) (lf 1826977)) (lf 3342673)) (node (node (lf 31337759301641) (lf 8043744272225569259548) (lf 31337759301641) (lf 31337759301641)) (node (lf 401441) (lf 1144042962843156570) (lf 401441) (lf 401441)) (node (lf 15906676909) (lf 882782498147827724) (lf 15906676909) (lf 15906676909)) (lf 126452897726488)) (node (node (lf 12013887651) (lf 139650056765492) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 1103489671851704356) (lf 58829979639883) (lf 58829979639883)) (node (lf 2089211) (lf 6789140497428692369440) (lf 2089211) (lf 2089211)) (lf 918836587893719098))) (node (node (node (lf 13221601413) (lf 17047683207) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 136354877718582) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761481) (lf 6272586614173472079880) (lf 1761481) (lf 1761481)) (node (lf 3309867) (lf 882806689014251576) (lf 3309867) (lf 3309867))) (node (node (lf 5435957261) (lf 1035945568885194776) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855638) (lf 8634031101774372962380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8634112179769926238370) (lf 6051207673089068548108) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244383)) (node (node (lf 120409073868947) (lf 8043591158634331406380) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042086981) (lf 1130504670667014152) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407411994799) (lf 6789140491931134230550) (lf 131407411994799) (lf 131407411994799)) (lf 139648445939723)) (node (node (lf 125906229502117) (lf 8043699249423435006004) (lf 125906229502117) (lf 125906229502117)) (node (lf 8634058123378647646346) (lf 1130504672948715562) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140204310257855) (lf 6789167521225479897124) (lf 140204310257855) (lf 140204310257855)) (lf 1026930675263766600))) (node (node (node (lf 221195) (lf 1035922479140667416) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 1144026468021010490) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066955) (lf 6789140484234552836104) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359035) (lf 107759119499332) (lf 3359035) (lf 3359035))) (node (node (lf 221203) (lf 7527046286976412385308) (lf 221203) (lf 221203)) (node (lf 1414162721943142426) (lf 8634040113371674230868) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7449927719) (lf 7010483400919983849484) (lf 7449927719) (lf 7449927719)) (lf 3539307)) (node (node (lf 121506840682637) (lf 1144024268058198060) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377247941) (lf 1130534357749841932) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056437) (lf 828744801788035094) (lf 2056437) (lf 2056437)) (lf 136350985707564)) (node (node (lf 11879637129) (lf 1144031965176578100) (lf 11879637129) (lf 11879637129)) (node (lf 990904631520952460) (lf 134702523285560) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3383707) (lf 882795692287361060) (lf 3383707) (lf 3383707)) (lf 1035940073810214988)))) (node (node (node (node (lf 1335429) (lf 136353803845643) (lf 1335429) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 136351924568118) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396576851988690042896) (lf 5682227753418909384712) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3162391) (lf 8191210143922015158310) (lf 3162391) (lf 3162391))) (node (node (lf 112711552868493) (lf 954865381221548056) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959857203) (lf 8486421118188385828936) (lf 3959857203) (lf 3959857203)) (node (lf 1576312102422429726) (lf 765686710423339016) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3244363)) (node (node (lf 47832447000599) (lf 8412616103305648078876) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 1117018066275565654) (lf 4228341815) (lf 4228341815)) (node (lf 9224444023324234498218) (lf 7010555458514021908492) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 85771235328024)) (node (node (lf 10625473221738958618640) (lf 8486529189186280128556) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4899512329) (lf 1130534358689366042) (lf 4899512329) (lf 4899512329)) (node (lf 7986798679) (lf 6789149501329412243482) (lf 7986798679) (lf 7986798679)) (lf 139650057429044))) (node (node (node (lf 2483101701) (lf 139653278367755) (lf 2483101701) (lf 2483101701)) (node (lf 1351106279510458404) (lf 136353669611574) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5704933445) (lf 6493929528659879837704) (lf 5704933445) (lf 5704933445)) (node (lf 3178785) (lf 909820590197129258) (lf 3178785) (lf 3178785))) (node (node (lf 1433745) (lf 1035940071326973976) (lf 1433745) (lf 1433745)) (node (lf 9002857885867424759972) (lf 8634058121173113978952) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6913040483) (lf 882780299124572168) (lf 6913040483) (lf 6913040483)) (lf 3490133)) (node (node (lf 10330428900450345598984) (lf 1117012564825030684) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 5033730115) (lf 1117021365750022244) (lf 5033730115) (lf 5033730115)) (node (lf 1648378493358686254) (lf 8781559983183671934988) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 16644136984)) (node (node (lf 55528894341157) (lf 1144016572013559860) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385788735498) (lf 134701181108260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056429) (lf 7010591498306157215776) (lf 2056429) (lf 2056429)) (lf 1026922976333217803))) (node (node (node (lf 1368199) (lf 900805692213133336) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 17047683126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 2040021) (lf 693629114774667272) (lf 2040021) (lf 2040021)) (node (lf 3522861) (lf 999900278654894136) (lf 3522861) (lf 3522861))) (node (node (lf 3288604689) (lf 1035947767908483096) (lf 3288604689) (lf 3288604689)) (node (lf 3825655861) (lf 8486466156383682871372) (lf 3825655861) (lf 3825655861)) (node (lf 1603338648727339044) (lf 7453160222693544607756) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3514795)) (node (node (lf 8043618171440365453450) (lf 954857684640120876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681115941660810297348) (lf 1130525561388253192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9372022478413690945710) (lf 7010510428015306260502) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 837764098019508268)) (node (node (lf 1324087980348203042) (lf 1144026467618357300) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 44535388921869) (lf 138000118448170) (lf 44535388921869) (lf 44535388921869)) (node (lf 1148555360443547838) (lf 765702103586127908) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 1053952273028038728))) (node (node (node (lf 1269899) (lf 900818886352863256) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 1117010367815008314) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029675210) (lf 8781388844198808289288) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506491) (lf 1071967769371410506) (lf 3506491) (lf 3506491))) (node (node (lf 14161207443) (lf 1144008873821437980) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276715) (lf 8634058127770183745620) (lf 105015911276715) (lf 105015911276715)) (node (lf 135255434215590) (lf 6272631652368769122316) (lf 135255434215590) (lf 135255434215590)) (lf 3359091)) (node (node (lf 8117414157133615939724) (lf 8486421102795223040044) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412670172896167502018) (lf 1130496975025029142) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2056439) (lf 855766397941694486) (lf 2056439) (lf 2056439)) (lf 900818886352863243)) (node (node (lf 12416491657) (lf 1117012566435643444) (lf 12416491657) (lf 12416491657)) (node (lf 1695823) (lf 1130525565012131902) (lf 1695823) (lf 1695823)) (node (lf 3260681) (lf 90166933454884) (lf 3260681) (lf 3260681)) (lf 136353133191244))))) (node (node (node (node (node (lf 548869) (lf 1035944469373550603) (lf 548869) (lf 548869)) (node (lf 101166211170440) (lf 8634112153373526245428) (lf 101166211170440) (lf 101166211170440)) (node (lf 647243) (lf 1130534361507938372) (lf 647243) (lf 647243)) (node (lf 3244301) (lf 8781415882289246978086) (lf 3244301) (lf 3244301))) (node (node (lf 42334217707533) (lf 1026919677798285336) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040583343) (lf 1117018064396517434) (lf 16040583343) (lf 16040583343)) (node (lf 14832853205) (lf 7453232278088559411208) (lf 14832853205) (lf 14832853205)) (lf 3178821)) (node (node (lf 5704458259) (lf 8486313007608072929308) (lf 5704458259) (lf 5704458259)) (node (lf 9224227824150619963546) (lf 1117018066141347924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 197919140249672) (lf 738667311682322444) (lf 197919140249672) (lf 197919140249672)) (lf 3539315)) (node (node (lf 4228128799) (lf 8634031084182186917932) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172896167501956) (lf 137998776270870) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2056403) (lf 909809595080851478) (lf 2056403) (lf 2056403)) (lf 954862086377865268))) (node (node (node (lf 1597575) (lf 1053962168632688730) (lf 1597575) (lf 1597575)) (node (lf 129205167038635) (lf 1026930672914726966) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107603027) (lf 6493884492663606050824) (lf 6107603027) (lf 6107603027)) (node (lf 3326231) (lf 91266445082662) (lf 3326231) (lf 3326231))) (node (node (lf 7527046286980976582794) (lf 139650459451416) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148170915) (lf 8043735289215570313288) (lf 12148170915) (lf 12148170915)) (node (lf 17114587355) (lf 8781442887394336833544) (lf 17114587355) (lf 17114587355)) (lf 3490125)) (node (node (lf 117657878806662) (lf 1144026466007744540) (lf 117657878806662) (lf 117657878806662)) (node (lf 139650796044462) (lf 1144042962574721110) (lf 139650796044462) (lf 139650796044462)) (node (lf 15906726117) (lf 828739302619283468) (lf 15906726117) (lf 15906726117)) (lf 102258473893899)) (node (node (lf 2885984291) (lf 1144042959756148780) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 1130514567882424352) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712130775) (lf 7010591495007622332442) (lf 16712130775) (lf 16712130775)) (lf 126452897726518))) (node (node (node (lf 303109) (lf 136354877718539) (lf 303109) (lf 303109)) (node (lf 103915728511147) (lf 1035947767908483126) (lf 103915728511147) (lf 103915728511147)) (node (lf 1761367) (lf 675614716265152520) (lf 1761367) (lf 1761367)) (node (lf 3227941) (lf 7231979461982978293816) (lf 3227941) (lf 3227941))) (node (node (lf 1695879) (lf 1026937269984591896) (lf 1695879) (lf 1695879)) (node (lf 34638441930791) (lf 1144039663100264520) (lf 34638441930791) (lf 34638441930791)) (node (lf 15772459235) (lf 8191264170624869285896) (lf 15772459235) (lf 15772459235)) (lf 3391835)) (node (node (lf 50031738707987) (lf 1117019161894895644) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161633475) (lf 1130480481410842632) (lf 14161633475) (lf 14161633475)) (node (lf 17114718439) (lf 693636812966674454) (lf 17114718439) (lf 17114718439)) (lf 954848892238331932)) (node (node (lf 125905692565667) (lf 8412616116499787612212) (lf 125905692565667) (lf 125905692565667)) (node (lf 129206375243971) (lf 1130507971215212582) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007229) (lf 882793493264105504) (lf 2007229) (lf 2007229)) (lf 136351924568075))) (node (node (node (lf 1188989885118226436) (lf 136349911056408) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 7449485359) (lf 8412616119798322495546) (lf 7449485359) (lf 7449485359)) (node (lf 52232909840411) (lf 7453205256490795139080) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 882809985938522174) (lf 3473717) (lf 3473717))) (node (node (lf 11879456909) (lf 139653278367768) (lf 11879456909) (lf 11879456909)) (node (lf 16644513972) (lf 1144034165810479180) (lf 16644513972) (lf 16644513972)) (node (lf 1099008066820260004) (lf 7010456379322219577356) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3539301)) (node (node (lf 1946378253) (lf 1116994973712465964) (lf 1946378253) (lf 1946378253)) (node (lf 125907840311491) (lf 1130494775330652172) (lf 125907840311491) (lf 125907840311491)) (node (lf 1949872) (lf 7010528442413815775254) (lf 1949872) (lf 1949872)) (lf 981879286095626284)) (node (node (lf 15503515811) (lf 8634031088580233429044) (lf 15503515811) (lf 15503515811)) (node (lf 1495237412451287052) (lf 1130514568956166192) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3227907) (lf 7010591500505180471332) (lf 3227907) (lf 3227907)) (lf 136352864755784)))) (node (node (node (node (lf 286739) (lf 136353669611531) (lf 286739) (lf 286739)) (node (lf 32438747504683) (lf 139654621200436) (lf 32438747504683) (lf 32438747504683)) (node (lf 909391) (lf 1130534361910591562) (lf 909391) (lf 909391)) (node (lf 3162383) (lf 7453313359374526644262) (lf 3162383) (lf 3162383))) (node (node (lf 81000833945388945089052676) (lf 139650056749080) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450159) (lf 1144040761672384570) (lf 1450159) (lf 1450159)) (node (lf 1810637) (lf 8781397851398063046664) (lf 1810637) (lf 1810637)) (lf 3162439)) (node (node (lf 5704458245) (lf 918820090991263772) (lf 5704458245) (lf 5704458245)) (node (lf 12685107373) (lf 1117021364676280404) (lf 12685107373) (lf 12685107373)) (node (lf 1630363545429098538) (lf 6789167508031340363788) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3219847)) (node (node (lf 6375596059) (lf 8412679162496524402732) (lf 6375596059) (lf 6375596059)) (node (lf 1468220762757857346) (lf 1130494776270176282) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 1728691) (lf 6272613645666841002010) (lf 1728691) (lf 1728691)) (lf 1035926879402246196))) (node (node (node (lf 1335443) (lf 136354072715354) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 954875276826345526) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916691) (lf 8190984947447971807240) (lf 14295916691) (lf 14295916691)) (node (lf 3277083) (lf 7453313361573549899818) (lf 3277083) (lf 3277083))) (node (node (lf 253963) (lf 981894675969933336) (lf 253963) (lf 253963)) (node (lf 837768498751226002) (lf 1117009269242888264) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 140202699612367) (lf 828737105206640648) (lf 140202699612367) (lf 140202699612367)) (lf 3244369)) (node (node (lf 3825410071) (lf 8634031075386093895708) (lf 3825410071) (lf 3825410071)) (node (lf 4228325409) (lf 1117019166055645274) (lf 4228325409) (lf 4228325409)) (node (lf 1941709) (lf 7453340366678639755276) (lf 1941709) (lf 1941709)) (lf 116557561364504)) (node (node (lf 15235063971) (lf 981883680853508148) (lf 15235063971) (lf 15235063971)) (node (lf 13490487432) (lf 1130494776941264932) (lf 13490487432) (lf 13490487432)) (node (lf 1144050661371723990) (lf 882790194729222170) (lf 1144050661371723990) (lf 1144050661371723990)) (lf 16644137014))) (node (node (node (lf 11074084997) (lf 136355146424426) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 136354743484470) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108007568553951382) (lf 5903651732698609958920) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260711) (lf 855785091249979448) (lf 3260711) (lf 3260711))) (node (node (lf 1140957193) (lf 139652204494872) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 139654621364296) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007331) (lf 999873891047030792) (lf 15504007331) (lf 15504007331)) (lf 3539291)) (node (node (lf 102814874558611) (lf 810742494550982700) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412161093) (lf 1130494775062216712) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114718383) (lf 720658410730946582) (lf 17114718383) (lf 17114718383)) (lf 1035913685531148316)) (node (node (lf 12148056197) (lf 1144024268595068980) (lf 12148056197) (lf 12148056197)) (node (lf 8043708269824413548682) (lf 1130525563401519142) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1126034063100707004) (lf 999887085186564128) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 918844284475113544))) (node (node (node (lf 900799099506311300) (lf 918828887084204056) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 1144024268997722170) (lf 4228243495) (lf 4228243495)) (node (lf 1558295504352788506) (lf 6125057697579801018376) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408183) (lf 909834882237677636) (lf 3408183) (lf 3408183))) (node (node (lf 792721505079361672) (lf 136355146186776) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1414164371814629418) (lf 139654621397068) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7449944167) (lf 8781343810401557757964) (lf 7449944167) (lf 7449944167)) (lf 3441003)) (node (node (lf 103914654638235) (lf 8043681230626878980140) (lf 103914654638235) (lf 103914654638235)) (node (lf 125908377215173) (lf 1130514566540247052) (lf 125908377215173) (lf 125908377215173)) (node (lf 679987) (lf 7231952421693516349462) (lf 679987) (lf 679987)) (lf 1053936877918584843)) (node (node (lf 12416508069) (lf 8486466143189543338036) (lf 12416508069) (lf 12416508069)) (node (lf 130305886871693) (lf 1130514569493037112) (lf 130305886871693) (lf 130305886871693)) (node (lf 3326211) (lf 8191183121224739258404) (lf 3326211) (lf 3326211)) (lf 1026932874287022156)))) (node (node (node (node (lf 1106053) (lf 1035945568885194763) (lf 1106053) (lf 1106053)) (node (lf 58827831861283) (lf 981886979388424246) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040845519) (lf 1130534363252768862) (lf 16040845519) (lf 16040845519)) (node (lf 3293455) (lf 8781478932684030279718) (lf 3293455) (lf 3293455))) (node (node (lf 86321394720901) (lf 128649974431768) (lf 86321394720901) (lf 86321394720901)) (node (lf 1450129) (lf 7822338331533634011208) (lf 1450129) (lf 1450129)) (node (lf 14832738461) (lf 7231889363602151653384) (lf 14832738461) (lf 14832738461)) (lf 3293511)) (node (node (lf 10182981046451145162756) (lf 1116994972638724124) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12684992669) (lf 1117012568717344854) (lf 12684992669) (lf 12684992669)) (node (lf 131407411962027) (lf 765688907835981836) (lf 131407411962027) (lf 131407411962027)) (lf 126452897726475)) (node (node (lf 1318945) (lf 8634058105779951190060) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 1130514567479771162) (lf 1646665) (lf 1646665)) (node (lf 2007253) (lf 7231844337501482516506) (lf 2007253) (lf 2007253)) (lf 136351522545716))) (node (node (node (lf 1089541) (lf 1053967664244621323) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 963886874261880886) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 6051207670890045292552) (lf 14698569923) (lf 14698569923)) (node (lf 3473693) (lf 7453367404769078444074) (lf 3473693) (lf 3473693))) (node (node (lf 9961593105864873607178) (lf 136352864206872) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 101716973740197) (lf 1117010368754532424) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810593) (lf 855758701360300040) (lf 1810593) (lf 1810593)) (lf 3375445)) (node (node (lf 2214797321) (lf 8486466129995403804700) (lf 2214797321) (lf 2214797321)) (node (lf 1441185969377509408) (lf 139654621511770) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 15906480301) (lf 882782499758440460) (lf 15906480301) (lf 15906480301)) (lf 126453166161944)) (node (node (lf 15235113123) (lf 7379535397975390371892) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 1130514568150859812) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056427) (lf 6789149504627947126816) (lf 2056427) (lf 2056427)) (lf 954865381221548043))) (node (node (node (lf 13221798021) (lf 17047683083) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 139653412601910) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 2040023) (lf 6493947543058389352456) (lf 2040023) (lf 2040023)) (node (lf 3375405) (lf 909828285167910968) (lf 3375405) (lf 3375405))) (node (node (lf 2214731785) (lf 1053959967663112216) (lf 2214731785) (lf 2214731785)) (node (lf 93696104703966975552176150) (lf 1117009269511323724) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1876069) (lf 6272568601973985820684) (lf 1876069) (lf 1876069)) (lf 3277151)) (node (node (lf 837755303000948874) (lf 8633886968994110799916) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 46734412128261) (lf 1130507969201946632) (lf 46734412128261) (lf 46734412128261)) (node (lf 140203773485263) (lf 7231862349700968775702) (lf 140203773485263) (lf 140203773485263)) (lf 810742494416699403)) (node (node (lf 125905692565637) (lf 8412634130898297126964) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634058124478159274122) (lf 1130507971483648042) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773386943) (lf 7010528450110397169700) (lf 140203773386943) (lf 140203773386943)) (lf 1026930672914726923))) (node (node (node (lf 352267) (lf 1053936877918584856) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 1117009268303364154) (lf 11879702695) (lf 11879702695)) (node (lf 122610245066907) (lf 7453223270889304653832) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391803) (lf 999906876395864132) (lf 3391803) (lf 3391803))) (node (node (lf 1812127763) (lf 7822194192156302082076) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559987) (lf 1117010369559838804) (lf 105016045559987) (lf 105016045559987)) (node (lf 135255904018658) (lf 7231844329804901122060) (lf 135255904018658) (lf 135255904018658)) (lf 3285391)) (node (node (lf 846764701413228684) (lf 7822338316140471222316) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 117111747289221) (lf 1130488178931875862) (lf 117111747289221) (lf 117111747289221)) (node (lf 2007267) (lf 8781478923887937257494) (lf 2007267) (lf 2007267)) (lf 139649519812619)) (node (node (lf 12416508041) (lf 8412697181293080428596) (lf 12416508041) (lf 12416508041)) (node (lf 1062962225558880396) (lf 1130511271360757822) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3178761) (lf 8191237164420267802660) (lf 3178761) (lf 3178761)) (lf 1053954470104891403)))) (node (node (node (node (lf 1597573) (lf 136353804279894) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 139650459451446) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1513254010252525584) (lf 5903588682303826657288) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3211543) (lf 855775195645329446) (lf 3211543) (lf 3211543))) (node (node (lf 112711552966797) (lf 981886979388424216) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 8633995070778330677320) (lf 3959873587) (lf 3959873587)) (node (lf 1576312102153994270) (lf 8781415865796572561416) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3342667)) (node (node (lf 10256632915856673923090) (lf 1117002669220233244) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 34638576148527) (lf 1144039664039788630) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224444023324234301610) (lf 7453277316283856453644) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 94560952975371)) (node (node (lf 10805813393) (lf 1117018063456993324) (lf 10805813393) (lf 10805813393)) (node (lf 7047094345) (lf 1130493677161185312) (lf 7047094345) (lf 7047094345)) (node (lf 7986798647) (lf 7010510430214329516058) (lf 7986798647) (lf 7986798647)) (lf 139650056749067))) (node (node (node (lf 4630585349) (lf 1053968765702455398) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510458380) (lf 139652204494902) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 186922681647172) (lf 6789077433839769534472) (lf 186922681647172) (lf 186922681647172)) (node (lf 3211553) (lf 8781478938181588418608) (lf 3211553) (lf 3211553))) (node (node (lf 1695889) (lf 136353132675096) (lf 1695889) (lf 1695889)) (node (lf 1098981675520925874) (lf 1117012567777820744) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 7181475939) (lf 8191237149027105013768) (lf 7181475939) (lf 7181475939)) (lf 3539285)) (node (node (lf 1269787) (lf 8634103132980131954716) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 139654621593700) (lf 614467) (lf 614467)) (node (lf 16040943847) (lf 76972793921548) (lf 16040943847) (lf 16040943847)) (lf 774704907143184412)) (node (node (lf 10773132750418740527108) (lf 7527172400960118521908) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 113813212455107) (lf 1130534359360454692) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056413) (lf 828750297735561248) (lf 2056413) (lf 2056413)) (lf 1026922978950807610))) (node (node (node (lf 1122313) (lf 963856087935844376) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 7527172404258653405242) (lf 1433647) (lf 1433647)) (node (lf 16711852233) (lf 8191047997842755108872) (lf 16711852233) (lf 16711852233)) (node (lf 3178801) (lf 101162049732664) (lf 3178801) (lf 3178801))) (node (node (lf 5436088337) (lf 1053962166686400536) (lf 5436088337) (lf 5436088337)) (node (lf 31339772813337) (lf 1117010369022967884) (lf 31339772813337) (lf 31339772813337)) (node (lf 1603336999258325028) (lf 675616916899020812) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375461)) (node (node (lf 981886983751221386) (lf 981879282806997036) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 112713432342723) (lf 137997836943368) (lf 112713432342723) (lf 112713432342723)) (node (lf 16040960177) (lf 7453232285785140805654) (lf 16040960177) (lf 16040960177)) (lf 900814488306286603)) (node (node (lf 1324114368627269666) (lf 7896161325630509187124) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 42336231399437) (lf 1130525563669954602) (lf 42336231399437) (lf 42336231399437)) (node (lf 1148555359906676926) (lf 6789194542823244169252) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 1053952271081603083))) (node (node (node (lf 1400971) (lf 918833285130780696) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 1144031965579231290) (lf 12819226795) (lf 12819226795)) (node (lf 9224371956933029675162) (lf 6272640657369000624136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522875) (lf 122052770775120) (lf 3522875) (lf 3522875))) (node (node (lf 12013756563) (lf 7379508363183486566428) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 1117012568583127124) (lf 105015911276699) (lf 105015911276699)) (node (lf 135255904018598) (lf 6789140486433576091660) (lf 135255904018598) (lf 135255904018598)) (lf 3391859)) (node (node (lf 990895282651873420) (lf 1117004869317263404) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7822338331541218279556) (lf 1103483073842315286) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2023651) (lf 8191210135125922136086) (lf 2023651) (lf 2023651)) (lf 900818890849321012)) (node (node (lf 12416589961) (lf 1144034164199866420) (lf 12416589961) (lf 12416589961)) (node (lf 5436465227) (lf 138001460822078) (lf 5436465227) (lf 5436465227)) (node (lf 3293449) (lf 999889284209819684) (lf 3293449) (lf 3293449)) (lf 963886874261880843))))))
set_option maxRecDepth 524288 in
private def p25420 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e5e60b844917153e5617585b50b6e16ec5494f939712119c5c245e78e12179a7c8c5b90b6a16ec54282eb16fa2f7c22484a09f1f16f42b04f8d816e3e2e307870d0bee019a7c4c16317453e1e1ec841a9f0b04b40904037806e019a7aac2cd1eaa2e727c1c50b07793e0605b860f0e1a17dc7bfc03f073a019a7bec3d717b53dee2fd86ae9527142c5494f7984d60bac0088013029a0edc10f4f77881e101c6074f758c1e02da7b9c3a1084109c67b9827104e62f1a7b9cbd104de3002777ceef03bd1c461ff80b68dff1c4437f8570949b16e42da85bb149a0c745424f7181ae01a27b7c03d00c5000e09880d704c6000a77acbe31e562efa2ffc5bf0971000e00186d90ca2077400780051de9000e2ff8625000529362dc85b51499187630e870d1e013c2e00a80b71e16179232ac6d90ca93db613d855c9e5706b47954f6b80b61134093468b8e121a2a7b4c6810d313d9e03d85b70b7609241164f399e7202da7b2c611016d3c3617580b71e1a05227b1c0b71d2f108474b860e9ec309ec2b04f3f80fe193a795c5b70b7601fc122822e9dc717ec303421985d6086274ec07704312f962e085bd0b6e16ec12e825b134f09d4118464f8b6e16ec32746778e2219da33ac6b50c1b1a04306460b8caa1b64305424d80f6039c1268f3e8c9f06c413e82308c37185c05b4619972a3b945c142d3853a0bc2166c1151ea50a8e3278e9c841f16dc2dd8ee903ba3cac5c84115822a16d42db8293134d045608a8e9c826b0a7415a41158c32193c15186790e1619c433a87130cc608cc14f8f631dca3bec5c1815b17ae083c09a8bc705a62fb4166811485a707bc0f98bb3046a2f9209acefb0466056c5eb80771dca2e0c1658bed026a08d411c8be516da07fc5ab80e71dca2e0c03e85b90b6e16ec0af8f17004600c45d281851dc60ff406583d704f62fe42058c0082b701f42db85bb1ec104d65f68bb3056a07f40fc8b5717ca036401d8ee5170603cc096815a822b3b9477d8b83178e0b4c7b28bb303e207b45ab8be5007604d406c80630bf21c3c30d80f305ba04527b2c5890b8215d416d81bb057a15f42db82b30b66282a7b1c64f0b6a16ec1928b949ec308bc7afc02f1dbd0a8e32782a29ebb09d47acc2810ac93c7e0fc85688c9f0c7430cc5b50b6e296a151c2f105e60a8c14f829d041e3d6477d86188c47037c20d461984662e545ab8ee517063d6c5b680e31e3e05b45d2812b1dca2e0c0718f1f02da2e940c2811f0c3a188c38686f70c32193c08a8ee9008e2f1c0f88bb29eb708e411b8bb303f62f927accefb172a3b945c18f5b174a3c5c5b680cf025a3d627adcee51706035c0988f598076056e03185f90e1e186c08ac07d0b7216ec08a816102b53d5e14382791e053d565c8850b172d3a5674a8b4a9ea716f42b44f5189fa15727a7c33f00293d3676d8f029e97038c78f4f4980b604922fdc7090bf53d1e05b8f2102453d1638986749e8713d45e54f418e1e181279fc05301413cf638786529e7702dc0478f398c1e1c343014f3780aa029278fc07b009a0282325c05b00de17042df85ed809a05fa2f1c64b0ca2178c2f685f70d2e3c7a79ac613016d17a605b860f0c26178c2f485f70d263c7e78f80669e6702dc1c886131e631c243494f2f849608b2796c6510db21a5a795c1a304613ca60d481de9e4f0cfc22483949e4b00bc1184ee580fa3b9232fc0b70c1e178c32f828a8007018c001811e9e4702dc790c6210e12184a78fc00707213c7603a807717213c6e386861c9dc700f406b813100c602dc77185f68c5f1bdc3174ef39de6192a78cc18b023d3c5e0b68efe9e2b1c3c3164f138e1a1a3a788c401031e3c3e05b860f0bc61aac20d4f0d8c5a3c2e38786109e133c0c783c5bb0b6a3c1613c83269e0716f42b14f018c7a067277fc5bb0b723bf603e815a9df716ec2da83249df316ec77bc5b5064d3bd608f80630c3a3bce38685f69de31c3c30d4eed80fe3bb2756c0811d593bbe32880b70bda185a772c5bb0b723b92776c27f04593bae03e8ee49dd306a40ee4ee7889a12c2772c0f902bd3b8e386860e9dc302f41934edf8b7616e476ec07d02bd3b6e2dd85b51db30a1c19346738a8e176a2f9c5f30ce51c0638086749daf026c1fd466d8e2619b2380c7130cc50b5608e82d48d8f1c042b846b98e161ae2362c6c50e2618ca361c5b50b46176a2f8c11d08d61b1c2f886c308953b562da85a30a9a176a769c5a31da3164c2d945f58bea1b142344ecf8d6e3b3638986c49d9715c4364870b0e011b0638986c08ccb1c2c3324ec988ae12c2763c02f00621352762c4970136067c0be4ec3836e0a041154ec184fe08a275fc27d04553af6212843e9d77006c018837e9d730c1475b807f035a09fc11543098b760c3c1844eb78b760c2275ac05901d201ba759c6951d631bdc31147b980fe0c243dc4eaf8186031c01a4ead88260f5a755c0e903413aa62b0856904f63a9e20b80ca9d4b123c1fc4ea387fe107a750c0e900b20eb40374e9f891e0fea74ec5b50b6e16ec5494e9b88363a663478e978e1a1aaa74acb5908ce2d72749c59903a213aa748c5370b0e15e4747c497062e173a746c4970b9d3a2e140822c9d1306c41144e87891e173a742c3b308dd3a0e216842f006939b614f831d05dd387673684f51c393a060d8827d03d5) (q (ReplayFast.packedGroup 6 0x51c2da8037082612c422380810b6e0f5c1a0833907a60f640f0826b031a01d405b860f0c261c3438486ab0d26087a3e2c3a70835194e04085b90b6e0f5c1a0802707a616f413b80cb01ce3a7a10fc64f071e0e7460140379f4a00da10ec5850afa16d47cd403783c209ac01b8f9518120e8403a818d016e184c38486930c1e1c342fb821d17a63df210ec00700cd00de2de856903c209ac03a818d016e183c38686ab043e09dc01b8f73181100de0f0826b00ea063405b86130e121a4c308870f0ca618b4307870d0d5617dc17581470b7216d42db85bb1ef22ebc1d0864f071e0f641d983dd088e00dc3e2821d096208cc05f8417014a2dd210fc1470b0a15f42da85b7043e303c20b8f50843f07841358075031a02dc30987090d26184438786530c5a183c38686ab05d6051c7bc821f175e09ec60a421f8b7216d41d0864f071e0ecc223821f096206a420b8bd0975f16e42da85b7175e12c4223839509da157460a4baf882e3052327c3a1083507860c6814700ea07843278baf1f3e103c2008c14975f10045ee464f8b7216d420984b1088e02042db83d706820ce418d8baf0c9e3e7c13880b70c1e184c38687090bee1a4c603838f072a0e7427a8bc8975f16e420980810b6e0f5c1a0833907a60f645ec8baf073a1a3c38686ab08362f720f0c14717c23ddc5df8273031a01d405b860f0e1a1aac0f08f3f1ee62f725d7c5b90b6a12c4223838f07422f720f0cbbf028e3bd403f827300ea063405b86130e12193434985b70b762ebc5e58f4303be07840d18013059e08c41ca8b85018a2faa5d7c075016e184c38486930b7216d419f8f2f175e03242588447071e0e845e64baf80fe184438785e500ea16dc2dd8231034606b45d7803d01ea0052797c33f00fe02dc30987090d2616e42da85b70b7613d41ca84470962032411881a31ddd3bd61398075031a02dc30987090d262f6c5e084f51f162f725dfc14717c2303c5df83ff18292efe5f1807f0c9e0c6c138818d00ea02dc30786130e1a1c242fb8693067e2efc1d08c14977f01fc2dc85b50b6e16ec1c78067088e00e401e84b116ea2efc0648f2e83bb184c384864d17c601fc3278bd1063609c42db85bb1dea09d40d2823103ba009401782cf024a2e2a5f0c18d00ea3e8c79f8fa51f3a2f8434783a30e1a1aac2108bdc9f4b101c2008c089f473e847a94f9d8b7216d420b84b1088e16dc5db833f072a0e3c27683a11f3a15727d0c5b5082e16142be8f9b8b6e3d4613d8f509f3313d47774f8d89ea2a2a7b3c2751ecd3dfe1938bfa9e6f183c38686ab1ee53c467c383d49e133e8c1eb4c1989e6306274cc38f08360ce41ec83d498033c246004c079efe301a602c039012117a627a85e897d7111c094453d816e185c36c86f90a792f4e2778c0c828f3e3c2dc85b717a6051c040841507a60f5c1ec83390682301401f839d182201d406d840117d6097c1438bfd031a3e325f5c40101b616d42db855d09da107474c8f7c828f2f4c0a3827b050e2fac1998bfc828f2f4c60885b50b76051c79b8bdf1e2206347d24f118b6a16dc2ae84ed17a6302c7c08bfd1e223e2e1ff833f1ef93e062da85b70aba13b41ff80db00ea09ac05b86110c261c3c384862d0ca61a4c7bc8f7d87420e4279bc5b70b7a16ec03f822d0462009406582950ad1051e5e98c0b182216d42dd81471f493c4660583ff01b601d434987090c2602dc1308f0717d5051e5e983a1017e030c1ff80db028e01d40c68be717be09ac05b860f0c221c3438786ab0ca610741ec83b307b60f7410e8c0516e608cc79b4be78b6e16ec3278231179e06b41378f8b17752f4e5e9828704be032406084670b7216dc5f38bf917f60f4c1ec8f9a97cf2f4c13d825f01920304233818f00ea16e42db8be707a60f5c1ec83411f362fa460180d9081a3e025f3c33317cd2f4e2df85b90b7a16dc7be8bd301023c425e9c5b517a63e627becbd308ce16d42dd84151ef92f4e2df85b90b7a16dc5e98081082a3c467d083d297a72f4c1358fa897a7119c0c780750b7216dc7888bd30102105401383d69f53119c0c780751812036c20180b70c1e1c343558fa78806036c7b94f4f888e049a5e9c18f17a53c466048403176d051e0a281471e223e9c1438f4f17f93e9e2da85bb1e9e3e961938bfc9f47009c0654f9988ce16ec7bec32717f13c467be80750b7216dc7cc8081082a0f4c1ec8fa304be0a1c7888bfa9f4716f42db8f99010216e420a83d30b7e3e861eb834107f6009c06580e71ea53e667be84671f413df623385b90b6e16ec1758f99004a008401380c5018e08c47be4f4f80ea16dc2dd82eb17be01fc32782811f3e08c45e78c0b034606b41378bbb007a304406d83ff016e184438785e51e9d3e862da85bb1db22fe27cfc5bb00fe16dc1408231006616e420a83d69f330bac0a28bd39f32103423380750b7e16e42de85b7176e020420a83d307ae0f64019834107f62f4c0728f9b01963e761408bdc976f16dc2dd8bdb181201fc327828101b62eda7ccc40d08ce01d42df85b90b7a16dc2dd8f99010210541e983d707b200cc1a083fb17a63e6c5ee828104613e6e03a8f1181b60e847884bd38b6e16ec12f8265019608c40738bd29f3316dc2dd8ba717b6302406b807f0c9e0a045dbc23107422f2c0d6826f176e3e2e05b803d1f15) (ReplayFast.packedGroup 6 0x3e120f0c27b006e17042df81e106723cfc5ee8b91080201f477f8821043e285e07380ed0301208601b8b911dca2df403e812d00760b3420a841710422f7c418c3b7104b0e8422486d180ca0e3c349cf130bed0ce610e81e104f600dc0618415082e1b44410868f04de0ce20f0c0cf01b6078219cc07907fa00dc05b86130e121a4c3028b99037e0ce47728f27170d1b4601b85b90b6e16ec5c786d11781208601b85b90b6e16ec5cb8bdb0da33c940af4605806e0b341d986048d1f06440ca8b891dca2e6a302c07907423c3a01bc0371e9a3c1c01b4141978e30042dc85850afa16dc28084f5165900de01b814101b2033c06d86048ca70a3c06546058b7216d42dd8be917f61a640f045e99e2a1a420a3c2eb059e285a0a0cf53028e050420083fd080e194c60443278b7216d42dd86988283051c13b8ef9028106fe20b8c10828305040a38f3f006e16e42da85bb17f61a645ee4141828e09dc02e803700ea16e42dd81bf064e06346018f0701da032c03d80810f762db45fc81410c090c9e19381470b7609dc77b4327837e17a47c783a1028e09dc79f8645064e2ff2322c3a10b7216d4258844716e90c9e01b805f0b7216dc2dd8bdf1f020bac1938c0a8bd3051c13b81bf0b6a017401b85b907ae03b441880ca87af12642ff43278f7629941e983d706be0eba0dfc14704ee16d42dd83271f1e105c0df849d831a063c5fe41bf882e051c79f80751e6e02dc0df803707421084355870d0da21272138c197097106fe5fe826b17bd051e7838147037e2fea0eecc01178e16e42c2857d0b6e16ec27a8501104220945968a81019609d45eb828d042626520dfc147037e0ff410e840f182906fe0a38bcd031a01d40df821d04e202dc01b85b90b0a15f42da850103ba13d459841bf831a051c01b80750b7216d42db85bb018603242f48271016e183c38686030bee191454282eb17ba07847958231045a00e45dc81a304663dbc0df810b0119077601b85b90b6a16ec34c81dc8bd306340a38075082a30245e6833f04de02dc30987090d260ce41c883a318250ce62798c12828f10042f48bc7028e16e42da8bff0962087422383a10d1e0ce25ffc03700ea105c2098c0117f213d419f8f8b17fe3b663488b678e1e1a6a2f4c401028e17a410e827116cd3a6603f827501952d9e2dc85b50962111c10e8075031a02dc30987090d260ce2327c08107a50ce61d083388bd306340a3803700ea105c2098271016e183c308870d0e1e1aac34d85e917962f4419f8b670c9d17a61d0857d082e161428080c700ea063405b86130e121a4c308870f0c5a00dc2dc85bb0bd20bac0a68a8101e2004407b84f5071e3d3c5c545e980ea063405b85e903b93a5e07680ca983316dc2dd807f045a301e14a80ca97ff3e0c1dc8bd707ba3d9c5b6469985d62a120a3c07508020e840a3821d04e21a645fe818f1ec51a660a3821d04e20e84200803700ea16e42db818d016e184c30a87090dee1a4c36b8339088e17fc076869901020f5c0138031019609d40938f908d33184c38486930c221c3c34d857d0b0a1404200803700ea1a647be8bff1e8613d41dc8b679f060f745e08f6716cd2ffe30987090d26100401b857d0b0a140434c8f7d17cf30645e846998b7216d41c68b3086730e3c1c98339067e2f647a18c0e828f0e842008075028e2ff45e3818f0d3209c47b14699880200dc03a841517f20cfc34c8f8b176f13cc5ff46998d221a4c38787090d36184c1dc80b707ba09a4306cb6d1ece2f5a0a3c3a1080201d40c6814704e2106405b860f0e1a1aac30684470d32031c06185b90b6e049c0188f108d3301d40c680b70c2a1bdc36b80c9018600dc2db85bb1f223e5c5f382310892068c7cc8b7a8c1b184c38486930c1e1c3435580c3074210042dc85b71d31051e0c680c9018e030c20080750b6e16ec0a384470c1a02dc135826f179e2f04224823116f600bc093460d8742100474b4147882a063406480c30742100403a85b70b76051c05b826b04de2edc5e0833f1ece08b41c78b6704661a641ee860d1809051e30886130e1e1c243168693028e0e3a5f0c0c7024e063406480c300ea16dc2dd802f01e208c40a6814b05d63e220a3c18d006e01d4008833f029a0bac5db40378b6a16ec01b814701b2036c5fd8f0517d12f2605b8f2102412efe05b860f0c261c3438485f70d262ebe0328007071d051e5d78f03028e16d401b85bb1db22fea5bac285177d051e5d785b9028e16d45ba84b1088e00dc78183a108022efc143868f071e0ce419f8bd917f12ebe01b8bc9175e2f82601c5b50b76060c1958ba497c309dc2da85bb1efd2ebe5e48b750ca600dc5d78f0717f12ebe5ba81470b7216d42588447074210045d74bbf880216d42db855d09da2efa5e4c03717923c1c5fd4bd98b7216dc5e9c08107ad2f2601b8b75043a30045e484f51e0e2f1a5e4cb75028e16e42da84b1088e00dc10e8c010742103c5dfc68f07252ebe19f838f0d1f1a3c38686ab08412dd60a384171f1d181601c83dd011e181438786ad0c9d00de0a3803701ae036c25a8ba8843f017413b80ca83c32dc47b38bdc806f087c0a38037082607842de840116ea194c2b44b75810216e42db841307ae0d0419c8031004e01d45e68c03035200fc1ce80670bee1c342f0801501ee04945c3421f8b72))) (q (ReplayFast.packedGroup 6 0xb3403e85bf0b7a01e41da83b70766087c137819103c606fc1fc83f3009a161c0d48ee90ca21b642f586b3054601bc1cb835f006a03c400a85b3008e2e7a2d9c62302662fc22c3cba1065e2f12151c62501e6047a137cb79065e2e0210fcba3065e2f52107c3b3037d078e16482cf178902de09f82cd1dca01f401b85b70b762d3c5ac8b4d169209bc0c382cf016e2d842858b5104ea3d7c11840b780f200dc2db85bb04f62d6c30883ff016e184c384864d041e078c0d181a904622d42107c03709e62d7a092cf53041e049401b81f51695083e092820f1ea600dc151420f9ea6049410785e703ea00dc5ac8f9516c1083e0928037041e04942c385e703ea0bac07680370aea15f42ff807b03e616cc10f85b90b762a0a2ffc03716b603b42df85b90b7a16ec5a383f907ba1ed4538821f9d2a105c10f45e7824a3cfc01b81f516a1161e7a98125006e0a8c0928037041e161c09281f51e7e00dc5b08f9516a1161e09280370546049479f8f1d031a161c5ed8c090c5a30341358401073e3d8a2c3c18d024a09dc2da85b70bfe105c2ae84ed1e7e3c740fa849d806e2d443088b5b16be09ac1ff833f064f0e7c79942a383ea2d5a107c1f516b1078603f8e8a83bb0a042ae41bf8b6a28d20a0c0590281051630a80b6824b04947a9414188aa01ba092cf8f0b7605042db807f04ea08c47b385bf0afa16f42c383f9037e105c0a28b9b172a2e5c5c78b9916ca04941ee8b77089e0b3c2248a30828b05040df84170b7a16fc7b383f90b7616dc03f8275046208342dc857d0b0e05145fc8bfb0c1a2ff409283dd08ce2e0c227844915b506fe2dd85b700fe09d411880251831051603a81bf0b6e050403f82750b7608c47b38fa11f4a04940a28bcb170a30245b78c0b04de0b3c07b8147889203547a341459f4201d47b385bb0b6e01fc13a8231034608b41198f2b028a03dc3078c1117762dcc19f804307ba035404880150bce181a0a2c5bd0b7e0fe42dc85b51f262e1c5b183dd15cd04960178025024905062c2857d0b6e16ec0a381bf1eaa06345fc8bc717ae30042858501028213d40a28a8a837f06fc5ca8fa10d1d06fe7d0849c828f07740a3857d037e00dc2c285b70a0207845ab8bf9178e30045c184f50a160c9c52941e18afa051c2c2850103ba3d540df85bb05d607845e58b85181e3d0c1678a1883c307740a38f55037e0bac0f0857d0b0a14041078bd10a160a8a107c5b70b760b3c5c583d31f1907862be85850a0216dc2dd8a1b1432142c5f341dd828e06fc5eb8bc116fa0b3c2c2857d0b6a14040f08a56828f06fc0a38b95171e2ddc167857d0b6a161c7d0844f173611245224147837e07742be85b90b0e3e842278147041e2fe45e38bfd170611242338a41064f0b2c0ff8bec841f161c2be8fa1089e16ec17585ff149a3e4c1078bcb18160b3c2248a14843b2dec1638b80841f16fc2de85b70b763e4c2338bcf059e286c1d98a1307f219141f94147806e16e42dd8b4f16922d5c74a814683bb2f5c5ed8bc116fa0b3c5be85b90afa161c7d0844f17be11242338a40837f18140df8f55043a083c07585b90b6a0c9c5fc81dd08ce3b9c5fe43278afa161428080eb00b616ec17583271796303c27a87c30ca50c9e2dc85b51dce0bac2da85b70b762a4c1938c16843b06fc09484a90831083e01b85850afa16dc2dd8b4f16ae2d645b082eb0a1614047c641bf843a06fc0768037041e192c5a5420f882e06fc07680370d32083c3258b5c8d3303b401b8b590c9704a475584550c95083e0df86051e3a083c38786d30d3104a602d81288d33119c1fe805b17d6126a107c46707fa1a6c107832717f60cfc1dc83dd07b62db45fb8645809a3a82107c467006e16e42da85bb0d322d5a0dfc339037e2e645c680df041e08720dfc21d0c0a0ce420b820f0c4218b41938bab01be06fa316cc0901be2e9a310cbfb01be2e92193c467064d184601b8b4d01be2d6a302cf8f043a2f6c5c88bd7082e183c5ef4339867209ac1348bc686730ce45eb420f882e0ff478e8037016e18141078611172a2d2c5c782c703fe2e4a308c3fd016e184c384864d082e18445e38bb71e51184601b8a4d1d2a07fc3088467179e0b1c5f9461197960b1c5f7420f87fa02dc30987090c9a030c13d8611041e2e3a308c3fd016e184c384864d082e3ba45e38bcb179e183e2338a4c8c0b185437b86d70c221c3c31683fd17ae2f6c5c88bdf08ce126c2238be0806f00dc7ab85bb1dee00da1e9c3d3171500de7a980371f1d0f4e2858b7c83c32f8c27a8bc0806f00dc2e085bf0b7216ec13d862103c22e545fd807d1dfe057c01183d3006e1864096803b07fa105420b8bf917fa0cfc41241e183c2293219cc26f17810786310827b006e17042df85b90b7607845ca8bfb00fa3bfc0af802307a600dc30c812d00760b341fe8415082e2fe44188bfc83c3188413d80370b8216fc2dc85bb067207845cc807d1dfe057c01183d3942e032a0f0c5b70c420ce40f0826b00ee00dc2dc840107420874322868f016e1814307870d0d563e9c20e8b9b18160f6403e83d28c4300dc06b80cf01b62ea45b88f1717310ce601b84170d1e10541fe80c303c209ac03b85b90b7602dc30987090c4220845cc81bf1dca057c19c8b86904300dc2dc85bb0c0a2e5c6058ee502be2e1419cc0f10892) (q (ReplayFast.packedGroup 6 0x8aa5adc07900ee2e120a3cb5f028e2d6c70d451180f201dc29c85410a212e1e03c80770a5a14944198841170b12fc28945118a2221025c1c42708dd0cae13f830106552e0603d80e501952df6244848296f701540514b798c9e2f4c1a08e9e96ef2de40c58b7696f32de46a181931b592de60c8818d032a35125bbc18f031a35fa5bacf410d212dce19f83a30d270e443498066824711243478eb30245036601f80d90752019a5b8c4cd0a352db6248818096cb13d469e4b6396c6319c0678cf896c7035c0688c2a96c301340514b5f828e35ea5aec0f91e912d6e16782cb1c912d6607c815696af03fc152815696ab10c424284a308f91c46293871084df134c1374b518b9615823e2c18f0f892d3e03b826b1e19185e24783f28bd7185c2f54b4d9de6077a5a5c34306fd2d2661580d519892d1e34186c908d12cc62568a9295b712ac549c54d0b0d2a2e2d584ab0ae92a0601c83a707c20194771808e94e31804311842094a714a429046f98df23dba526c5570b0d286e29285ce9433131c2724a1784f20c8a50ac5251427150428f49a780b6032a031c0cf0072018a4a7c0ed034120c61368f34904b0cec1c748218a86032a3e2c40d1ddd1ee60148f488f6b1be4031463f833a023c7a0863e8e270a1c7534711898e1482387c5250a411c3614e82ee8e170e0c2998ea48df31be42fe47098a9e032a383c03307011c162c985ce8e0719fc78046fd9cda1bee33585708df3184c0ce46f7817a0c8a36cc6d906451bc622681288ddb148426384d303b11bae17481488dc71b6c09a46e18bf6019a36ec5990b260b9a36dc5ef0cc51b6614385868daf19fc0df46cd86760e4212bc5ab0b0d094e12b85cb04a5094602980e504a21b1e0b980a08d7b175c143832881f700bc07d82bf03b11ad614380ca80d317ec03445f38be615c21a2c17302ea173a1a1c34506861642359c18f0cfd1a9e1918325050e1a962d5869f8956161a10cc07704311a6e06d87c48d33100c210468f88123c9a346c07d0f711a262dd8eb880070614001468580e6301201bc0371d29052603a8148812301cc048409580e6025210dc0770435052e03a814a829b01d40a6408d80e602321ddc07907750ee603c83b8811f01cc047409380e6024a1dec079077906e62da81b88d071c2c36346718e1619c2314c70b0c511a0638586e08c8f1c24323467f8e1a3dd22f0c70d0bc119ce34286828cd71a1433f465d8d0a19aa32cc6850cb918ee342863a8ca31b74366464d8dba1af2325c6dd0d4d18e636e86388c931bec37846458df61a92321c6fb0dc517be38985ee8c5b1c4c376462b8d021baa312c6810db5188e34086b48c431a0434646198db21be230bc6d90c91185637b86d68c271bdc32145e58e1e1792308c70f0d1115c638385708c1f1c142b8460d8e0615c22f7c6fd0ae100562f780148bd717ac00a45e58bca00522f0c5e10029181607b8f188bff16d433945e780fe3b0a2efc07f1d7d177603f8ec0879f02041e740a980f602a2052c07b0149139e2ca84e68583166416042c38b320b0a1e8c08107a10f5604083d48a3b16dc28e41eb80ba07aa118c07f046108a603f8228845701fc115422d80fe08b22edc07f1d1108be03f822e8bb316d42ef45b38b6a176a182c5bb0609161e2da85d88aeb16d42ee447f8b7211fa290c5b70a4112062dc8480890716e4241447d8b7211f2037c05900dd028e03d80a2814301ec05040a780f6029a093c05b024d13962ca84e489d7165427544e98b2a13a2222c5970889147e2db851e8a4716dc291451b8b6e146a15fc599057d0b162cc82c4857b166415e430b8b760c2a183c5bb060d0c0e2dd830282b301f40ac415780fa055a0aec07d02b904561d88114841f01fc107449d80a23a8220fc05d1d010f4e01b8b5c876f00dc5ac43b5806e2d5219cc03716910b3601b8b56854700dc5af426f89a200d210fc6fb0cb105e6292856882ef05e42e68176843b172c2b441e3891e14dc1f941bf8d56107a0dcc5410bbd051e0a38d5f0592383a0a3c2cf058e35c2092c6810d3d047e386862a822b3c1c05bcf53024a3b9409f8037016e3cfc08a81f303ea2d5c5ac8b4916a22d5408f826b0a160b2478b80ed028e2d8208fc0b7024a00dc08f8b5882bf00c41c2411f806e2d340c3807904ee3cfc02e807d0b7216ec24e84ed03d600bc0af40b7824a04fc03e80370b8215d42dc85890b7602dc78b815f005e083c19c811f0c322d5c5e38b6d17ae07fc0fd8f5b17da0afc5d98be50596087208fc07d0b7216ec0af802f041e03c40768f17027e0b3477281bf03c6051c0f185bf0b7a0fe408f81b917de04bc5c2421d8566253a0dfc1ff037d083e2db85bb134d047e2df85bd07f206e45ed8c0f170a30245b780770322047c20280d51e45051e2dc85bb00fa057c0788023027e0b3477285bf0b7a09ec06583f907fa105c347820f17b62e146048b6f181601dc0a3420f841e29320f1c1e3043906fe52680370b7e16f45a78b5916920b3c1d983f9037d02de092813f006e02dc30c8b5717f22f1c5d2818503fe2fb4165821f00f22f1c19c8bd71dd2194436c861717f61884388421f8526056a0dcca4d07a60ecc0df82cf1782142c5e840b7824a02dc07581ff03f60a4c0ad8125067206e45d3832f17dd06e62c285890372293402c8ee5027e) (ReplayFast.packedGroup 6 0x127e3138625093d3c761d08f1c9df3031c062802717b23be405b44e1980e1382793c2691e513c96247837e9e4714c42e743b7804e005c2cb85950705045608a83b69e4301646664f1d8746397a78cc027002e0e0c299837e80131a547988eb11e6a00240904cbd873632f2788c4c509cd3c362cc8e8c89ff13fc2bf84fa981b16546064f058a6e027c1fd4f03804e005c297852d07013b0e2d48ec29def031c0138ef69e030cfc1dc4c4f9e02307c0b38c4e9e0305a40b18c1c9dff06f42704efb802a3da41ca4ef78a5e14941e8469380b20e7c6574005802600143494ef580b601641cf8c4a9de701641cf8c6a9ddf14b42724d4980b6352208cc11b02323c2a5bacb75011d3ba602c8ee787420e7c6674ee58a6a173a6a4c78f1a92016c02c8139187f04ac61f4d4980b61e3c02c8c35025e31923c7c137025a04ec6a4474b8f1e3a343a54ee38256311a76cc2cf1b893b0e02e854709fd3b065d783829d7f0c342e74e8d862a3a3275cc48b0b9d1cc639a872907161cc25d7c05d0bfb131427e45e38bfa1a541d08bae83bf178c0ef46e188361b843574ea7809a038c0374523899a148a750c0bf017a175c2ae4e9586820f3a23bc4771db93a2e05080a51d130c44746414d88ce05325f3c26117cd186e0c9861a9d0303940b680a09c0b0d242c84de1882a14541a483d09b5b2e7c6af4d958c921b2a6bfcb791d4924163168662918f0ec42864863920a231c43181111255231e0858113118d24164438905021a278a362c6c502d535ee2a385a90b0d35a625f84da9abf124425c4d458862113a6a1c4c509c9347632586e4975312fc5d4850c9a0312fc36f862d0a1933d618b8537013e09621b9c36306e600d20afc01b02bd33b602a80a899cf3804707850b1c2d137625f84dd17472e8c37341d580f601fc29a81d504b51c2e040807b005a006438583f499a3020403f857f0e1d17fe2d485fe9833169c7684c1784d219fa60ac5a51da1284e2928a1298270d54608c60f181f193421f4c0d8a5a173a605c49707f11d1e242874697f3123c2978bf898131374603c6430ccd14f6205853c980b08e411a8d1c9807340411b8de097f3020403d83f88f0f12fc26e4747810201f425384808e870ecc234472f810201f42438bf88e471d0c3a3872302261cba3a3c10d02161e1a3a1c71d0e8604443a342d58b420b52600c213076638d46b482cf1c092ffe25f821317fb0ecc2894bfb8cba1afa5fcc42b09052fde24c846a85eb084c17a850f17e7192433d4bf18c86136a5b9c40716e5284e040807f14252fae5f5816302ce33d25f7c6770cdd2fae5f58d9497db15042b24beb82d2339a41fc055014906d60da81b70b211fbe2c881b71d6d1f5603b82610c350ef6203833f072a3b641de45e1834a1782124c0e7049202921f4c48f07d2173a346c275048a06b411442d9809e01ba12bc2d90faa095c34647d589561a3619482790acd0b660d084510d4e124435e842308aa0b62211c4310e2d0b6614383290d7a115c17382d903420c5477d86a705d21244211868d101a201a211cefb062a12442cc85cf050e0ca42d586bd0d4e15342a085470a5a14c4297855f0d3e009402c805b00ba15ac1158205089e3adc0dd8423027e20ac21f86bb0d6e190c76687d51d0a1fbc41ac4bf09bd1f5641a883f0fba140c270469f97c2032c03e8eb68ad715ac3e683530fdd15ae1aa834f0fa90b662c182a50d3d0b46168856b05b12fa623383b897cf08dc046860b1d3905260c580f702912f9635e856697c73dec20e4be180fe09fc0654bdd8a5214725ebc48b02fd2f562f285f897a331342858c44979f015c01a4bcd834e08e474e469f86460c94143869e9797027412c4bc784c2069c11a821a9783103c2778390977703e40934bb9860209fc1914bb788a211541bf424f849e039c0524bb3891a173a425c43108fd08fe11f884a975709fc1944ba989b61a04377476b8a5a15a21c3c76b07cd0df61be801f070d2e9e02a83eb06820dfa5d2c57f09cd2e8e32e82b497430f245aa4b9b854a3ada5c9c42b08892e1e0ea82c2908f1ae421f48418c5a195a419c4c70a35208e24483c908f9205e24587168ed718b4350471782a611fa288c4cb099200d2179c42b08f908fe288823e852b0a34603423f902e12b417986cb0c922e1c10f871700e201cc03b85650512211c2d9827901960a5411f876a902f20cc288c2f30d9619242884471861e173a179c07500f20bcc211847108de208a238c47105e616042c3854d0a9e2e4c38b807100ea01e40398077086210e440b884109722e046768449024e3342420c4390b02161c2a6854f0aea11ec4038157060212e45c08d148e9b201c2ec42f385e61d342388b930e2e01c44038833908e161a403c54f0a9a1f065cf84b885e72e4c23884b9032e1f045cd82f3108e15d23e0c47100ea01cc2b985950b0e20cc2a0816b108218dc3248b5a85e70c6c5c98471100e208c23f85b500ea01cc03b85cf02d60bec31987c11e8a0bca5cfc19f01952e6e03a8073170e1bd4138c63b04e205aa423c5a3108d11c603a80790932129c2558823102e10a42384b99970212e25cac6a90cb20902403c07500f22e0c23788070852114440b4b9380ea01e4242848d10462e0c40345778aee146a5c6c2270a392e2e32286ca97130a7417a4b5f835a)))) (q (q (ReplayFast.packedGroup 6 0x309402787f688f702bc03980771a2e1d5c298876107b211ec20a86f5184a1f7c3fbccfd05671f5c1598d0e8fbf07ec2b347d783fe159a37ac0ab00020e8437a806688f701cc03b807519c614b42e4864f07a211ec019834103b2344c67e8d1909b21114431475f8fae06f43af46f5815602cc5384331803a007c11580c907a109063ab800b0a62177c12086f504fe0a042ec83308deb177c3b083d9045608b401983d507a210543de83318a5a01e403b84ff047e1bd419847bd8b92161c2ec85810f6b0c0423f46f58dea19643de43318982144a057c75700160cc405785c901ca12e2057c5310ec20f64052804d014e05840558001015e01d403c80770fbe369464c816d1b7604dc3da47df87b20294029804d003a177c40a465b82a61202198c75700161d841ec85c9066202fc071864f07a200cc00f8341068e14c406c84450eae1d841ec80a90a5a076432d43318ec20f642e48531107e029c052801d003e0134029833107aa0f44064822b0cb51dbe2e585c90ec7054c3adc47f0b1e3ada32dc7610b9201d403b852d0cb61d6c6cd816d09711d6e1d7875b0fae0d3c401475b837a1d8a32dc07500f201cc03b83e71b461a8435481531e8a196427d875a84831d8403c807300ee1dbc2968837037a090432d864b07ce0d541a8880b08b61f7a27dc07500ee2e22198c01f17260f5206cc0bd017e08ac01983d080171d5c3b083d900ea01e403980770a621fdc0058da51a2a0cc4029824f1d020364715433180f201dc0398d150a5a1d8429883d91bb60cc4073824f1c7a38ec41f804d1c6e32641d384d9075e1f5a198c07700f201cc68a87610a620f6471584fb01ca2f9403b80791b7638ac1988e3489f701cc03b80791a2a01d46d280a702da036619a8dba80171fdc29885df001602f4115822d035a0a5c03a807900e60364675830109e32ebc074820481b3038c102400b8eae14c42ef87f70a5a002c058807900e62d8468684fb1a3e305c0d681d9045634ec0278057050230ac6998d3d01b213c45a644fb80e601e42ef8d0d0abe09d469d8d3d045613c40db84fb047d305e038820500b2159c5dfc417176f0a040654baf80f201cc6978d1f066233e25b0c5df0ec20f64052801d009a014c40ac22b04ea08123fbc7570ec214c41ec85cb00ea01cc03b841307a2193c019801f069211e43fb8ce3014a093c0728da1066a363a3fbc07500e6177c117822b017a09fc14080a5060a33bc67085830a0313d4280823e8edf14c43b7476386aa1d8a3dec07300ee1ddc3f8883c8eb701cc03b87bd0eb61fc60de82408f27054c323478188b6203a3b0c52d0ec214bc3f847618a5e14c403980770ec214940de87f7048221045ad47578a4a1e4c296878d16b61bcc325807900e614bc3c083e70a621d5c03b86f50cb2205426c8240902b14b43c685250f262d6c3778681097e14bc3c084db06a21df41aa845b0f09201618683028da32efc000800d0da11d2e182830b061e179a363c0e50d8d1c562c684fc83bf131c29384e6800b00140ef46d786aa20d223bcb0b06aa2baa080c10108ed1a4e0718b608c8f10ac23f45df8362177a31fc04b074a13641ad460389220c5c79141ab835607aa2f0c05501410aee03a80f703163c2a023c05b00b2011c15d8ef5188d110e303864703810aee023805b07420e8c6c5404785760e741d083a3008e39d21f4c49308890ede0b680a28577011c79b42a3895635ea0dfc427087d011e02383970d26016415182bb025a3c841f481bf18d2017402c8c8909e6114425a88150892332a0dfc3971e0604b41cb83e908ba110c77c83b7004e005c2e785e1070213140df84e68bc30e5c09683e908ba3be41db80bb0c06016463443e99df20edc013801707060dfc78c83e9098a2ebc79985b108c50fa602e80591e420fa42798c8887d32014088810d0e950aee39c845d0d261ce42d88397004e005c1c18baf08ae1cc2151c12b0d260e5c0138017054616c422b845d1d821cc2151c12b0e71011e1cb83b70d2601640138017073e0fa40958f25008e0dfc1c08bb708ba1cc42628f030546139c2e781bf85760b9a023c3e902561c5406f8185073e0e84349805d00b20f6431f8c31191a0fac66485e1194a06fc02381f918f5178613186d6837f0cfc02c83a1073e0174646812b01be1c5420080f30d2632940fc8c7b0bc206fa31fc0410c7d0fa61f4839f07420e5c1db8059182e3be464e8c3107e23d3a64ec397073e0e841db8059004e005c1c08c311df202ec00b80a50a6a3d3a60bc3a11de50fa61f483a100b2114422e8ef3096a3b9c224881a87d301041f446039d1a06821f4c397076e0e8401380c701063c745ec801706fe0f6406a8073073e100406280bb00ba01640128ef3191a12d41f48ee7032606840b083170622023c1148603182e327278ec3971e32009c00b8ea506fd1b5e06f818508021b5a74ec47902b11f5674e86550fa9343603980791a191a4e02c8f1d0d2632b27a9c193089204827a8c1f909cd3d3e05d834503413d3624483f88263061406b81309e8f05a4068808e9d1b3a341734f4381760682792c027002e1234792463f82d218fa79bc0591e6e32f46604f3787360e647904f3380ba3cbe2d684fc997b0e7c65e4003859e000a098c1310f693cae11d80909a8714b46a14f2982de0682312c2131cd9) (q (ReplayFast.packedGroup 6 0x28045038355011612f41f386a30d021ae426d85031416272c22c8ebd13e1250e1d88943097e34341aa8d0f01160f9c350862d106f20dc2864d0f8b760bdc4ac4d0d8b760bdc4ed49438b76280c17bc593051a168c40183d1090a0d1c1a4870505ee164247ec6490b0e14e4286447388e61d8c47e893319de250a670c0530151250e47e822508e627ac3b18ad91626262c584808b037a2c2456c828d07a200cc00f834101520764681893b86a2249e2308ab091fb11cc3b18ce1129633bc11284730ec6338448688fd124e25344a181bd06aa1b5c37284570c9a3af449d476389160c443b14ce199c233f60898a0c99f30d1c7024ce182263384677cb91051a0f42670c485044a16ec1d88a0f0e0a281425f89dd06aa256c04583e70d4218b4286853916a1329604583e68017002c188815302fd305e23f8c038af2173a5ccc2890ad11ed64ac8a0313b6022c1aa8387170911ce112828d07a200cc7ae822a851b10542b04225861e16ec0408c17044a1ed45cc870508e60c1c146884707a2009c14a8568851b0a341944b99861e305c11287b5051a16ec6018b991625300e60b87b5061e089414685bb18062e660408485102a0f44013829517320962146c0bd01920a341e88259003e028a41bc5390ac11ed641b8ca50f6a2c4a41bc837194b164c652483799c21ed618785bb090a329441b85790f6933861128c039806283a65ec69304b932962428470993b10e40aa847e991b0a4c2b44c7b86aa3af2112c48b02a6089260bc30f0912008c3b18bb6979710542ae4bb780460c3c60b8023179611c42bd84b906122edc0d04c1787da305a5e5c02301020f042448bca98630d4c41e4c17852609625e5c30f097211c42bd83031e860a545e582870ac92f2e14a8bcb019511c62dd8470980b16d42d5859097f7091c2b2406d810201b401a4bb782b202fc0188bd28b8b1f8c3d682dd008d008e01185c5171f2edc2b045c5971e2fec18785bb0b8a123c3828b1297f70c3c11085bb17f6171424787051807044c4a645c5861e16ec2e285731d0d171618782210b762ebc549857517a60bf41a383490682164434f85c5013a0fea5fdc5bb17f6123c3828a0e97f716ec5d7848f097220545c08b7897cf00bc018823101922f4a5f2c64917092f065fd843e8a030dac2804baf804e2eba5dbc41517a60d042804baf818e2f4a5cec2950ac92e3e5c78560972f19343724b8f882a0a045c74b9186920d042724b8f846200cc5e94b8981f205625b2c29b09823b2a5b0c4c516992d3e0e684ea969b169427b4869822604444344a81868e00c42d388639e92113a423c5a3152520f62138b831d9e10fa40ac815152520de2ba88158ae6173a0e5c4150ac9008e0e58022878b09fc6d641cb8396122441b41cb81020f141e0883d013e0c5c0a888470462205413a81ca8e032e243808134908f00940d6829504b920f62448153106f3a4423f48338d061bbc289429186a63af2011c023091211fc24485b90af20a442e748158462031401a4291848e15a2112c47f0af216e423840238782008c244830f044a05541e280810972068405d809d052120160d084b8804720140ab802f004608c474c8f5890170a4c34c427d836209f41184805817a08c401781569007168c2ba4291852200d20e5c1cb04b90a461fd8057052209723fbc425108e1bba3efc5950b9d1b8606d86e08f2716ec7454777831a2d3a2f1c0db0bc51d860698be68ebf301460141238326048a3a5c58d0e951d5e0218f2a8e2f0e8c65e470b891e1c2a0a6c18f02991bd613c8e968d3314bc2b4468581aa2a0210cc26b0431196e06f86988bcf122c32d45db890e1e4a28bc0411e8d140624b8f048847122c21144f1819e1a12198c07500f22e5c03b8b911e7e2e3c7cf8b9d0b0a15f428042b3854a201211fc5271065075618981d481b3145c2f340b384fa176a057c5310a4a14bc00580af017e029c052876f003e0f52057c5310a4a14bc005864f07a21dbc00f80a88017036419880a480031494000400580a60762000c0af00ea01cc03c800119d601dc68a800b0eae14c429685df1a1a0014064822b045a06b41808d05047e1764059423f80f201cc2a48d3b09e608fa059c83d037a1dda002c0af0002001403980af00ee01e40008d150a62177c03a8ceb017a08ac11681ad06020a5c278400580e601e40028d38815708ac14082750acd0016039807700f2345429885df1a1a01e40398005185601640558b6509fe08fa055c07300f201dc68a8071176d001605580b3016201e403983a1000a13cc69d42418c9e0f44215806d86821112000c7570a6202bc3b083d900e601dc2968001017e03641e88033003e0d040ec8d1319fa345c1cc875f00da0eba000c757001614c4057876107b21724055800d000201cc03b82410dea1c5c20a8d171a360acc67e87df0fee3092159c07300ee346c68b880305663092401c0ab001a000403980770fef0e8403385f71e262f0468c4717815e01dc03985c90eae1d841ec800b0a62090437a8ef70a5a01c41e88033003e0d0406581d91a2633f4147807300ee34642b384d90a9e20f237ac07500e6177c23d80c9082a08ac1168033036e0f540a9847f19c233bc2c0850088f7193c1e88033068e1c5c117424184821d5c057807300ee1d841ec8d1708f6007c1e884150dea) (ReplayFast.packedGroup 6 0x2c3278023108e0f541a48415169a02bc5408927161a0e2c57c41098852260a011c00b158e042436380af00160ec4307852f004628f45838989037a123c3b786528c1f0ec43278a930b06166c2d58aff160e28f457b84bf05360b74214860f0ae21a0c328865d0dde11bc15a8b85027e06f4106830913111b1e0578b128d530ca4181410993d202be0058ac7015e002c5d780810212200c42383210d8e193a084c109015e002c2dd88370a5e008c24784b9078a205418886a9141520de08480af1af6002c3278a930b3616ac5058b251682296459e8aed084a12f414d8c12821302bc0058837158e042241bc00b0b76211c327852f004609c2084c00b015e0424297848f004620da1fecd69051b303c3724109801602bc6bd83b10c9e0f5406480bf07fa105454980330062007c1a086a50b06166c0938b05014a07641158b1f051a172c0008eb7027e2d9459d8355021220f40de899896cb2cac59c8a4f084e2d945c1494b8b9a12444a54ba3884a2c5a59dc4bf1a1a06f44bf4b1f9526160c5d185cb1d6e04fc50189fd044a276a582c00b0c9e14c45824ac78a5a2cea363c0cb0a5e24aa17bc4971dad008e297800b175e16ec040830f0f26008c40a8294844b0d5441e40af80161b1c2e485cb0a6202bc296852f163e118422b82f7044904266ec8df71a06355c6fa8dfb0212044413680d5032611245e44225844a283217bc00b0d8e14bc58f85c908c2115c298852d015e172c17b822587aa0d243278415169a0324019822b00620ec45638bb5027e05fc1124bb5976a0d5441e811111c52ed65738c3115450bde29785310a5a0ec417b4b1f8d8e002c29785c90a6214b405785cb0c9e03241ea8033045600c41d88b3f044a2cdc0bf813f107a1a5e1aa8aee85ef2774502895b13fe0d54213843f0d76190c32286490dae0bdc1f346198c321a5a363c00b0d8e16ec138800b0d8e164c2388793163d1ed61aa8353153d1b1e5a2800b0b761b1c2c987b5091e11c41384b8f884e0d4c21f47bd8b763a223c9c497176d1b1e0058b3b0f7a002c3638793091e20de25c828d07891e4e1ea8033003e0d040ec8a0f0b762bbc59f89a9129a0c442488355037a2ed42e746c78f7a002c1d88b37084e25345c78aef106e2cfa1e2cbaf01022f4c5bc801f01ca1b1c3c98e81014215ec75b83c506092e8e50189fd13b6109c41bc355106e1aec21f4023976e008c67a4b99806608aa138c28d04e2193a59dcb91051a2f4a3dec1130f792c7e3278b058526072a563cb1f16760e2c5634ad584560c0a4a5c1591d6d1ef60b0800b0b761ed45db87bc9287043444747bd941e09c614682708f6b002c146864e8d4724445e5427197a62de424784b90e0a007c363422582b20ca4183400b876208942e185c90a6214b429782710016252c23d8b0f126235ec4f48b0b147a2b5c4c48b07098206f4045892315aa199a005c27116220894298852f001609c449986a3044a09c41d887b5097e1ef40de89430116343c1a8892695ab087c32482430a1a0a2429c8566924f249c58949438a5e2b623dec53113151ed62968b088d4727ac138c2250a5e14b429885c90b860ec44a18d7b129611ec13886a30d53044c4a446a38d462422138c2250a6214bc4a1847b0b92170c4a5852d04e21ed43548941124a24540de86d70edf301c491447b8b921dbc23d84150f791aa677b853101021aa447d47b58b92170c297894b1dee020448586a98b921dbc40387bc84e3250c11285c90b8614bc4a583b1022614bc29685310b9617244ac89db14061ed40458355041a0f9c3ad86a9027e09c24a5c5bb0b46200c423858707a237841a3847f05fe16424a2c20d1709250e112852f0a62002c4a18cfd1295250e11285310a5e002c43482250a6214bc005890d076208942e485cb0a5a250c502894506aa022c1f386a10d5218b431d8b85041a1d6c09f816b032e172425c49458a5e27724a1c2250a62256a005c5c900161dba497c5810ae908964978224927f0a6c2cf85ee925f12243b188f692570a5c2b447d1808e1f42489c29b056924467b0856892033db42b448f7897223dc40248fd9ea23b4247bc0ed0ad12176088885c90b70a5c06547638b760c440a98c168ca712fc41a834d07f615842b480830a720a242868841048511ce14b865285ef08e45c24225844a0ec42398d7b0ec633bc42d82f711ee24bc4968911125624040de84c11246199c324850d0a7224c447cc5a30b0d0bde112847319de216c47c82f7130e2b5451d8b05037a022c4918667043e2e6412142f78b760ec447e8913037a20dc333892305ee28f2491c29b05ba0ad2489c5bb05ee2622487c29b05ba06f415a48fd8b760bdc58348f988e633bc42d85bb05ee27a242dc22508e61d8c6bd89431a26216c49188f9128a244c49f8355037a12f414d82dd11eb2e8c26f485b87621d8c47e84bf11ea044441b885b037a1b5c36f862d0a1a14e42c3859b0b4616ac48a89390536109430648fd8ec616ec17b894091eb12fc47a890f124a06f414d82dd0b4623f415a4d138ec616ec17b890a8ec716ec24583110ec6205423d4d0f87ce347426f4943844a11cc0898942906f12fc32488369a1b28cc575829b05ba167c15a86670cc619242f7850d084a14e43528ade91fb23f4333495785b63b4a4a1cd7b0762250c351c9d912ae))) (q (q (ReplayFast.packedGroup 6 0x2c2c51e8b0f08f60c44182860f1d6e0c6c2e98033041a0f545c288cd0dde04743388d8905a313d4168443b8b4611ec5998aff133220ac58b8a4b097e109436d85d113f90ac62b98e8c81370c4404d82b1089612bc21d856d8ada1f344d28aed14b20d545e0890e8f9b12fc4a2897f0f572b7c3b8c6db146515b657b8989161e12fc36d8a3c8877026c158844b095e11ec1888b1f0ada1ae42cc843b027e1dc4188894506aa213c21f85e70f9a1ada3b8c7f915be28cc2f384991d1622fa35cc9db128a282a2b6c44b095e11ec1888b1f15ee20344f48599087628f409f85e709323a2c466444b88f60c445998aff13322c5c57284bf084a0d5421f86bb0c86137c0dd81bd058627f2158c461089615b4158856f084e10a40848ad115ea2a9451b81bd06a20b7426742b18ada0ac4188846108f6164c21d813f163e1e2435c87b5087e1adc35f8ecd0cba11ac24c85e7112e1f7416f87aa8d730c444a2856b093211ac36486650d721dc23c4c789130e232c40486630bce1f367668bf68f131f3436486650f12260c4878a368f9b3a1423587eb1df11e2625f86811bf625745178dbb144515b62b684270852347c4ef456d8622118423d8593087604fc58f856d0f121ed421f86b71d9a11ac24c85e712ae1f723c4c31108c211ec2c9843b027e2c7c4a2856b093211ac36486650d72347c3b8cb8f1a5d15ae6bd85e70fe61f342b58a3a8be311ac36486b9037e0d4c5108e8b115115b623085f1097e347c4e889c11a060d4436f8d57073e136a225c3111d32118423d8b1f08961b0417b87630ada15bc21288f51482263416e8765837a133a3b1c461087e1aec35f86430cba34f43b188270eca06f441a4763887e1afc32e86bb0c86179c25680cb11be0ff441a8503037a29242a389948d832bf44c28a3915a62a9c0de82dd05360d44267444b862211ec58f8d1f13aa27b44f08789135e0d542d084250bce10fc24c86b70d822b1c22542f786aa1d8a04dc47b06222c7c6d28e05095e3a342cc85c305ee3a6404d884f0ee21eb440d8f03897e1b6a04dc5e7095a032c04d8d7e9d330c842a785b28db7168436d890e85ef27a43cb8f03027e179c24c846b0d921ae40df834d05ee3aa2702c3d908f62ccc57f8b17097e109474c859913fa192e5258e050c953c0e18883051d6e3b145f084ad0bcd369618884911b4928ee28183fc8ba30c4458f8491057e0b0c0fc85670ba2201a465c90f147517c657a88091476179c2d084990be2232a77cc4990bcd1d8e1a98a988bcf124440385868213109c08444af884e10a457b447b86222c7c2488153094e0c1430785e70ec60c84012847b1d8a12bc0654b979b2a3a12267cb970569079e26781e709f93bde1b2844497570c440a98baa9deb0b7452542b38386073c159446d906a0ecc36f8ecd08d93bce0e181cf00693b5e1948287050613fa767c94515dd3b2e29783fa8ceb19d420d4ec18a8e158274cce8d15c91f5613087d49d2316846084e8d8a5e1ef2745c5a10be13a2617088cc972f301c41a466986aa06f449186690c9a06fa5c5cb9710690f8e5c583e29b4b16ec6d245f58bea1b7a68ac5a11a290a3614686d6829f0c44017814e9c570c445d54e058b421b6e14d86da9a7302047844a49852e159a46fca49132e34e446f4dfb853616843414df7827e05ea6eccbbb024e00bc156860e9b7706f41a888349b4b14bc38247ef8b761fbc3074da38cb21b9a6d0c923180e1e1a68dc1bd09b90bf615582fd1a3512be25783c10901366e5c18d8f9b2a14326abc3b31a061a841f148f59492265c16e81bd11e9225e43b890f112d34f6512890f12dd34e616f8d33837a244a697c96b1442243c4df4d1f85ca3b4a4a2c3b306aa06fc41e86bb027e19244a28eb6887716ec3078eb7005e10ea68ec56903f60eba21dc033087606d2681cecd0c5a340a68dc6c3050208aa68bc59d1a2b1094608476f8b761dba689c539093223e2219c4331809235e209864e85670c441528b1f006a235c0628329056534365da805502fd340e1d98e8508da15b467ec4990a1a14e447c47dd808e1f72677c5831da12eae75b8bab0609327611c83e69863104c1e84c17869e3af2609c1ad0f25303e2968f10976f14b42754bb582f605fc07280a4975f109c7424b91803a00cc1bf4b6583a613aa59dc81511191ca602387288ef7011c3bd4a8191760c0a46bca8111ad2c7e03e802b0c1d2c163278413082a23e2563c11d11092a06062822a924f0c14183807f117523de03e807f060d235e18888bb006a053e0a7860e91770aac1568034906f01f403d817e902b0b741718898900b235c1d988ba8f2709d4115476f860603642c846f38a5a1c12138c5950a661ef2057c34107a901b629884708017002c1388baf091a02bc1ea80330062007c1a3806c8c9726644878a4a8c1f3adc182827f045502be249852f0b2e1ef423880ae878b163418140af892614bc25c80af0789008e379864b0045176e26581c509cd09c600585db0856121c64e82710a5e23da138c0af07a200cc013801f00d902be05f88048047022c1f3834d0889002e307852f0016008c2c987bd176e09c2011c0af00462c3a363c52d1721183e05780230016193c58788471621008e363860f0046002c29782718b7609c2363c60f0a5e008c2c9879308e1194e29685608c1f) (ReplayFast.packedGroup 6 0x283c20c8b4507fa0c0c2ef841103020a341588ea7003a1e4c001441186220424002801708b6114422e85971d1a0aac5078419168a0ff4181814f05ce37640cf84b502da104400e80aa88230584037847b0456076412f828119fe37bc6aa8ded1bce31d46f880d5032a1044096844907421b4223dc033035a0e0467f8d551bda37a463a812d0d090ff60a9814f05ce0bfc1808329019209e414382830c9e0ff416c8208883306f44d442ff817a0ca217ec9a3037a2822155c4910622183c00e8bb4840312f436d40058b76124400b85970622173c084845b08ba0b9c17e858305563a6417f85ff0aea16cc0f584b50abe0604753800504010bfe17e8583002e116c084845d092210ec18882ff106e17140bd42fd802e165c746810908ba1244173845b08760c442dd85cf163e0bf41818419096a0604753856b088a11ec0d680048ad7015441f8381017a2e6223dc5810b66157c105443f92fe06f44ed441989221d3217ec01702120bf21fecdd51be2142c6f542fd8622116c22e843b06420bf46af84ad0d7a292434f42fd86420c4458f85c5096a2e7c2e9800b0831053e40a814e85ef12fc28642d1882a34e2159c20905b2080a0a7cb3b05c226ca001cc751aaa37446ef8de7000636d2084c0170212053a158c4910302014c146c4910302029415884b8829f16ec248859706220a94161868902a60afc0a78b1f08a20b940f782b3004e10b422283430b5e13fc2a4854b09621f02084cd1f06220a9415f82c30386073c16d814f163e165c24885bb08b603bc7798e83088a17441a140ef808e1f8a04dcb9f0ad9025e2d585e680d735ec2a385ff095a159c190885a802f026c00b857b1d1a0a9415685830532163c035856b1626283c0848b37135206f434b846c80d70b4403580ef0212025c2558862821326945768b330cd2296204bc4bf012e109c084899312fe1a844b04109884e12fc0de846d06aa1eaa077c9db141626cc4fe8355097e109c60885a10b3e27cc1518a0880d7203440889e900d612ac2f34097962e1094325406b95ee26245878a3d15fe10a4781401788ae005c17e8583087e118414c856b00d6025c59a87b5037e1afc32e8ed105b60ad40de811110ed025e21f82fd002e15ac152828d00d6118404b811110f5025e0de846d06aa0d4c551406b962212fc230856b0d822be4214898b0db628fa00bc109087e163c1688b050b060c4424885bb0e0a3a6417e846106fa163414c8017106e05ec09f82ff0d86200c76a85390abe12641a58ed305b60bdc3ee80cb1176025c03580ee85ef11841fe8427084a0bdc3b2898c87fb12fc23083fd1b3611ac1d986c90be228c4332890f12f10ff623082f70ec504262c782d105fa10fc23086c1002e042457a842908f5042617e8311092210fc230801702f60bfc4018499062212440bd813f0b1e0b44360847b085204245688aa5037a0ff223dc58f05a21b042c18491062220dc0bd813f0f11005e1888491106e160c25a85c51006005c17f8bb485fb0a9421f846106fa0bf4506843f08c20df417e856b054a0a6425f847b051a109c4ee89f5136a1a861aa8e908ad7163c248831102a6205c24184a507a2007c5da447b887e11841be82fd054a27aa17ec2a50b060a642c7849106220bf41688b0508f627644f8879513ce1e444d88355084a168460884bd140e17fc2e282ff02f511ee2c782d108c20a9414c84bf08f615ac76986a105b61dea350c427054a12fc2c184610622124441b85c502f604fc17f86c3100614e424c8d9b076617c44e945c5896a179a2b5c9ed135e0bdc68a447b897e27444ef89ad12a627844e085a1076610a41a885ef1c6e1b7c35086b8887f15ec74642d1894e205a04dc311163e026c22b82d1109e124423d8b4485a3171404d82d108ae11542118311087e108c1888b1f09561a942d586d7084e25142b546d7892220ac40345c58136115c1888b1f0b8a2c4a35ccc9d10691716406849108f712ac40386a48847128c21142d18136115c1688b4505a226a41688bab162614bc2dd8f0d166e283c0de845508da0d4c567446d971606fa168c311163e12ac2d5845508ae0b442f3843b8b8a1e5a168c5991d19026e04d847b05a210ea21fcecf166d10ee1888b1317562cdc7678b4487fb0d4423642d185a20ff45888a0d022223c21fec2d1029e1184093837d16221ed459388f114b60474170843e85a338ac0a9831105a20a3435c8429097e38ac09f8311087625144c089dd0db628d2146cb1915ce266c58089ff06aa10940de828c85a30c440a78e2b024e054c16883fd0d732be44a28ae087fb38ac09f8311085210ec4a288c107fa28d221fc2e51add0ff6214811d08c20df4551835305860afc1fe8d8303fa0eac621443b93162b6421d8e850d921a0449d883485a32b9c58c8b0106aa109421f86bb0c861b5c0dd82d088f7026c6d2847a8adb10946fb8e8a88f714bc2dd8f0d0897283c589811111e510ee0dd81bd13d60b4617282bc856302fc258409b8622026c2d182b1087612bc2b685a3056210ec25785a906220b4435c844b15da2d041aa84bd087e1aec32184df03760b0a225c311128a168c3fc85d085a3168c257814f024e16a41888af7161e2b5c51e8b0b097e0ecc744844b027e3a1436486cb0ce219245c2850d041a0c0c466831b023a0b42225c5a90b46)) (q (ReplayFast.packedGroup 6 0x14c43824c9d88520ecc6fd86ef0a1931d62da85ce8e2301fc040871098cb0c4c0e482549887090c6d184de987f07ec34c4bcb979627a2618c0e905b12fde03e80ca97ab170c2b44bcb86aa276a5e0c5990b26283a5d5cf130d0d2e9625e893e96eb03544c383dd16e92e8e0c887cc91eb036c47a4b9987ba1b825c7c5c50d492e3644681bd11c92e2e498811112152df62a78562918712a42b0485f9106217c08988c296e338546ba82cf1c9d15462a884f68e0f007438341cd839a14d427344a9882e12a25a8c2e704052cd61c2845b07011eae0c581831869110602684408beb1eac1a080b689b7109c25f835509b60ecc2fa474388521d0a3e0c4cd0f812b6659a8ad902ce364a299c53309d52d3e24a8444967714fc5b84b3582d22b62593c4f31c152c7e7968f269633033c0334b0b850208c257ec35109b52bd65738e2309ea39f2573c4f309de3892570cae102ce058c67b4ae199d205a46cb4ad999e6058c6724ad390761dd40de879a8887010c11d84430ead2b460168380958f03dc0904aa3882611e474a4a5b88263a52524c1b50bb9290601c8064947714c4297897301162a8251bc08b10f128d60ab8a2f803628ba178c29f05e128c603b807519c528be018838093eb00cc01882af0685277e27989de93db0c5c295855e93bf374c26c8e188c330d04618453b89de0e5430c853a898f149c26349ad87922df24bec485094e11fa4a8c95112fd25ee1ff841c92a325ec4a8845d12ee0444437497b92fe0af44bd82e51da216944be850308c225aa15ec2e503a233bc15e85cb1359277618682c293b3074460749d388260f3a24dc49b02963c5436949b1841a1c324d6cba51da1266e02b87dc9023083411c88108cc3295416e8a08816b038420e40b1816a02c477d428b81c20a2c20e86230cc1261e203833f071d261607a8183029506de1168229036e146a4c1c0f91d39131e263851c9303150428e4647890e191a392c2e305ba1c924bcc68b06b50c16188830492bb14641e84957825a04ac635495397aa019a4a2c52b1719178e20085e2920304ac48047c18a4a1f02002c48b000924ee2da8c0c90b714d45a7475781a61d5a3f9c48510b505462458150838f14d40e346f9861a1fca29ec0790a790fde06b86f887eb0fdc2e483f4920306143e648f5874e00fc03248df85260724105443b890a10ea465c5470acd23062d18587050e200a3f1c31303920af23efc52d1d811d8e27285db06e51c2618985ce8d8f0aa415f45c58a9a1c22254c27b1d2d10ee25384b886eb24042b041c580aa05da08ac5950a5a045418a81d10b8904560e28497095210ec1ba8114895314b448885611a8613941f984c71795045629681c517f215a414b89110ac216541bc85db08c6032c2a486c70ad20a5c488856117f2032c25484151abe3a940b981148da301f404084828d8f0b9c36380bd051e01bc10546c785ce07ac363829704050de6296837916c907162968595038a0c5c0e685c589ce16141fe44e1852e3aa2225c73d05c61e6a220c0e301490da6264836909c904562e283fd03f604520e2c14f03890f2e27584e709920dfa0e2c1c50ed50b46296837b16c90716270852d08823c440fc81ed03f607140dd82971a8620fc225837b06d20f2c14788c105a1138629684411e2207ec0fc83b5089612543ef444188961254296844109ca162c22244418ec6112c1b481fb03f20ed4296859507fa0a5c0e981ed038a06ec46083cb051e0294168c32508a21f8c0948441096a2d4427082d10da11d8e1478297089614b427584e706f6132c0f586c785ce01bc10343cb851e0a5c22588c10a5a131c27386c70ec60f2c077872f01951f8e0bb8b5d02ee213c09f87e291831654296874c838f132c0e384e6912f09f427c853f0a9608c211ec2130479216e251884a909f1e3c61f8c6490570e2c59447c18a7e1472363c7c10d1a1b1a413c0b309fd205e03e807f1d6d20466828de3046e376a404c52d09cd17c62f885668ebf1d7c7148d110476375a3eec0810fb911ee18e89b482a3054423d47f980ae13923f5c1ad045d1b1e3b187eb0d8d1fce15282be8fd714b42a181cb047d1f8e45288ef111a21e410987008fbb0d0401a47cd81e604823e0c4c70a5a147429085430d8f1b1c1e7464b81ce192a3dac27f04611b0636089588f572f6405b4347868e0f3a3c4c2870ab91ae635c89a88ecb2a5418e8a5c8ec7131c296823f0a4206b434b44e18916138423f83d102a23aba3adc4af17462bfa3a6c5bb06220ff236bc0e70ad11b4652e8b4515de2cdc1d981468d8326ec1098a0a8d732d141098a948d433b9c73f46978a421514114468589ce1634161417182e2173a334c2a7055200d2325c5650be302f405f855c8ba3112462545c587fa158c76d80b68adb027c605456b863a229a2afc4910e0913a629585b70b9d1386245847c88f710e423f4419862e131c29582270a3a10640a9848b0eb61af4183441984e2131c29582270a3a148420a83cf0682073427444118a560c5c2db83fd8922173a15ac311057d0ac621b83d085573a945bc83bf1d590a3627082b4821304746b8401791ae002a002c1530905000e2488017000a1174084814f0006163c14c8445069a283c20c84cf1689000e084801708ba053c173831108a237642cb8e8d000a116c24882ab02a6) (ReplayFast.packedGroup 6 0x1f413681d5039a07fc2c6857f06120aea136c0c1005607ac388807f03f607fc13682bd01621ebc42987750f9221243dc821704260c745938d670596380a136c52d09ce162c2c6857f04da0aee76880c1064600ac0f587af0f361f2442482dd063a2c9a136c52d0e221654060808100f601fc03e830b0e9a205c19485cd1da61b443d788530f361dd43a9882f05ba2fe43fe808b07663492134c4f31845085606085fd0b520ca2043c00f0e22214c3d780c100fe00ac03e884903d6021c26081990f9202c418583070f36163c2c685cb0b9a1b44273882f0376248c331893f085206a6545881e83330c742798c8282431dac007411b8a5a046a044c00f0e220224421808789e6021a08dc4c50b4a13f478881ef1da1003e06080190056003c09087af0e7a06a442481eb042a09b41708199063a1f24058811b04d1066603d807f164e07f40cc426d81820c8c03d801900fe00ac058826d03b214c4187825884db02c45a84215824206a442480c1005607ac0148f490e7a1ebc0fd829303fe0b8410a8b27064602c456984f31ba1085618e87c901622b4c6aa82cf1ba106a609081a901820854194426983b22d4210bc0c1064508562a384ff03ea159a0d4c5ff10b10666129875f0ee906462c187148243006405c846100dd0466040807d0b021214241400f801e06440908087818200ac0f580c300fe01f463f8c53010e15740a6858d0652320c18582eb0f95021e060802b03d60204643840700f6308c03e8c5300fe31fc08c8c8f09de210c28f852b0a521db43fa83290332022c043877719050646060802b03d6020403f81910352321c08c8c8f09de285442141a9805213cc42487a90352111c093808100fe284c39b8843023a2f4461d41a989e60204016801900fe206422c84530fb60e0c1cd8c971976330c1348407067e142c29d4191805a00640c884f3109206a440c845908a61f6c1c18716835313cc3d48081005201fc223812703521cdc08e8c3b188a101c19f8b1f072106a61cf8737023a311a0ccc07d18a600a407b81988323030401581eb005206440cccf4918710646060802b03d60204643840700f6308c03e8c5300fe31fc07b81911916175c64184b51912318c06a81650eed064603e8c5303160204643833f080e00b400c844908ce128436a86d31e622d9c1c783b9072e0e6c1ec838119090536040807f0e1d02263dc80c1005607ac061807f0a1215740448119024313cc426411998fe142c6474089818200ac0f58081196a31146438ae7059e1ea2042c1650339003e042800f1dad021600784ed010201ec038807f00fa06643dc811901122ddc0428c1b18763124622826b081a0cfc62380d5064d022608c81210e5e05340c8807f0102326403d8c25005a006423083830112325a0c8c1210e5e020403d802d003201f41758c1d18b611841c18c5901130fd438b8088829b04843978081005a006403f807d08c212141c184830b1e1c5c18587b28243030c7644085982a0464276807b00fe01f40428c2f18be326c17581210d223c540b3814882430204663833f080e00b400c8391072e0e6c0918cbe810b06442768081005a006403f807d081a11240428c5b19320bac1358121072a0e4c19d83971976048e22e83828243020403f8c9900f630ac20680710d223cc479e8f35179a034c63b81f919410216276807b00fa1a3c3488f150242021460e82eb01ee0532090c68f0d2a1854224840d032201fc03e8c5508ce1282042c4ed0d1e3cc4206819100e201f413580851e6a035462e4119810232d403d8c29005a0064230845d07061c5c65983f501130f7c3e74085831603dc19f84070892119c091868f077a1a4434a8f1516ce3ac40a6814b0772048410a8217010a022408c419990b2003e00785fe823701fc03e830f060d003e060800f1da6046c3cd80b10645046e0078ed30f5e0b742a8800f1da6214c040807f192632ac2a3850b196102c603f807d061a2e6a007c8110352164c2a885a909da030405c807b005201fc03e819901620c8c08d82e903de07cc1298f49001e175c5a6858b0b1a1fbc18881a104da31546488c9f0f56099c29e426d834e314463e87ab04da14f2007c00f00fa17a40d38c5118f20aec61b45e980fe01f462a8c3b19360aee34785e90299066608d81f300f6066461380e11859066606980d5194502c60d4833f080e01ec014807f00fa02c462a8c251af6175c27f8c9f03de31c40f980431e92324461d8267057502c60d4833f080e154427680b10237151c27f40b1818201ec014807f00fa07bc19181f31e92094c08d8c57184e31cc61e8043047203dc15d87210eb20474058411b80f6046c11b82351841046e0148f4905d202e439087590ed21f5400181990236068461a41a98aa2030405c808100f601fc6158c99169206a40f78c7703e6010c0d382390646094c65082e90e421da43b0819b0006068463341a980fe020464c807d18b613b40388c8709fe09a40d485d70f8a331a5a4c08100f62d22408c55110a6151c03d807f09fe07bc0f982530eea2044619850b184a31c411d8c90986730cc653823b18f92046040807b00fe30ac4088c988aa316a4266855099df20ec28187e7005a00645fc8b35075d32362e58c8c99d3093434c4bfb8b9615045fd8980855f00cc01882ae99cb0a4c298856899c7))))) (q (q (q (ReplayFast.packedGroup 6 0x1e462308a0a8d7f165c5d94673891e12e2144ca0b08ae0a22235cbf10d750a26144846b1d822832235c9f108c2272c1c58a06866f02741554289941a12d450588110d860c6c2e484611396168c25389fb095627c421484ad0a5a28042e584990f221e5422e89e711160a4435b86bf1d9a19cc235813f0ace3b44144827905b60cdc065819b01ce05f44844811895627c42a38a07141611841c589ca8feb129c47c47ef8fa6107c18147db86fa0e0c02a8ea48fab38c469582371c7d1f0e4618568892b1f0c24a8cd68fa70a0c0f547cb87662e5c28647bd8a521ef237fc29f0dfd1c3e200841c8adb15b42c589ac84df09bc38747c5897a16742b8428d853a0a322adc5a9095a156c2c3453386d614ca3b0c4130ec11f0e04184951aa208ec6b247bf85060c8a3ddc0bd03411ece4e387b1937e0d544e042fb85f61ec4086811311111ec6464810b13c91ebe07280a68db31b642ba47ab88122fa23c4c50f17e60bba0eec1dd0f120c0a269c4d30ad9040618081008f5314bc743479d8a8216ca3c7c5b714351dfe1478b7c8ec71d8c2ed851106e62d923b6c54510410fa61bb83e88ed30c5c0bd476787f60fe43b0c34117a51d7e3ae8929021627823aec10d0222240a3acc0810826032a39fc73f1a42341c11a8d188e9f1d3c6b9813b188d1d3e097812d19591d0e2ca8ee487c70ecc1f187428e630c4c1548b868e1316e424486318b321c22304c3150585148629582270a4115b61e48a52832b14dc2b641258806065433f40dd81ba1cc2003c40301aa0f74233814b0c6218bc09286090772001c047473f8e7e38b411c8de48e7f08ec11b8ddc8e6f0a944ee403f807e0e9c315473184ce3cd2366c40107321b32397c51916151cae14281ea8e432f4c1e8848908fd1b560c486d4801300241c747178732209238ac1b504611c161ff833d07751b562018f62848f0164123426b80ee09ac79a46d386862f3a34bc0f91ed51a3e00d8eb48c57036c033461581c210822f4c6af084115ae53880668a8712d4227453d8a620a4c632453b951e0c7452b452394a20c74544451b92c60c744b444e18ad6226a250c1ab0415125624a8239046a336224accd5046e354a22cc2eb119d0ef624b83f2865f0cbc56c432788ee2ce2015c02b04b50c265e48009060f00441c742fb90ca24b4088890685d721a44a1890c85bf353c76c8db8857728fc18e8a7884d329fc18e8a44804b16dc29284b30e0a11740128253156222e40868921062a04444e740c785f63b82016c78f109e04e40978c34804b009401680c6804b0094091c717024639d41ce8ccc82470e841cc8cc0805b006401687110245009629285610a8624442b4802501d601bc00c80ca848f03ac06540c78a4a15a401284e0804f00740198382804b149422b80250ac214fc013804705b6031c25a82ba818f016477486a10746332a013c2530fd1009612980251da20b6c02387e8804b126405d82530a4a16dc012848f0e0a12e43f481a1008e1c9418a879c804b126429280c7004e09a41e784570ad216942bf80bb004a16c412384b70577352439842478a4a146c29085b70b261c1425c824703421d3434b42698b0214942db84850e0a11fc25c80bb1e51094e29282178a821582090c315092a20da08cc07b00fa2f5a015c01900560a4c0ec40898766363c23440878a5e1582010c5371d1d003e10b80210162003c3e487c3057a1efc28184610f65003e10b80c1005607ac01080b10f72003c02f832304a6021c3d7831d011213cc09040898042003c02f81d119dd021e06080b1064600ac0f580c3010201fc03e82e51da6081c13481c905763b442d38cd1023212c42ae8af5010e387423380890ecd094e060802101620c8c10b802b03d6003c02f88490f520b9418e820704a607243b682131086334476842178042085c167c2e5182909a618e87b084a701ec03f82de842f13b401080b1001e01ec03f87c90f5e09a427f82cf04a61dd410b831d05d6214c10982df85be3442175c08100fe148a16fc039019e020403f8b731c69094e03d807f03921f8c0f98252859f160c2c684f684d3151c42c42158072141c58c81a98c561802010c00f04d21e6c3d7805f0e7a0b7c01080291e9202e417381a1109d0086007826905ce1e6c3d7873d05be00a47a4821500420c443e4831d025a35b2010c2df004200b400c807d124e1f2418e8d6d10b204740d442bb89e6367a136c429127d09a622e846107461cac3bf81110fa5085624880c106460c4441b419999e2059c6c84121810201ec038807f00fa380c6cf8d0b1c3635746e981a7019e00e407b83a3067e254a044c7bb042620a2043c4ef09e6381a007c00f0242021c0448c0f03da0852044c5ff02362162043c121001e1c44060807b00fe00ac0f5826d05760bac10b8087057a022416781f9060e09a4184832704721d640cc875c864f13cc637430989e631fa183c21700fe1f0c3d488430eda084c18e8c9481130bac10b800f024209b404442eb801e0484296826d00fe01f417580870616160c2c688fc85d7003c2ca80b901820aec090852d0e9a02c4136802b03d601ec03e8329059e07e40d082eb189e1d3a175c07b04d213cc03d807f00fa31fc6378239189e1cfa167c00f024209b4060802b03d63b4c3d788490f360b742798c8085770a4c090426d80fe) (q (ReplayFast.packedGroup 6 0xa4c0e58bed16f113b608889aa85df0a7c17787890cf214e434186a51481130e26184ed15322a5c54d84270c162a7c25f8a5f1442141454e850b8a8e1efc27f4505863a0a7c2c985b50ae2167c282850b0df915c614f859f0ae21e243358213128625ac30181431231182e3e785a30b261504292879d11f2043c1a3855b808e2cc45ce434784fe16d40db8347149113b626184ed154e2aa41298aad14c2156c21484571549156e1d9855b15563b046bd8531093225b42348d9517fd156e25f83b31446141614f859f0d062d1c3778cfc89db130c1be84ed06aa094c282855b157a182c55d8ec10a6225bc3068ebd05462aca306c2130d6e3d147368a248c17094c282855b0c16109422b8ab28c170d543058a248ab7011c1aa84750fc2183456485470ab611cc2b3460d884e28a4305c4bd053e24ca282ca6508ea29aa276cab914ce182c2768ec11af617fc2a8853111ae2b0c4b88eed0766084c71e8e370a0a1ba471d8f130d99182e0238a671572109c3ec85a31582094c56183b30982182c47c849908d21b2c3248b310a26084c4b885311739182e02387d90a7202243e584990286201c48e410f942a043c43444c395422afc5368ac504a62abc2618d7b0932109c56683b308d21b2c76086490a622ffc4b944c38986003c5668acb0c161a9455b859d04490bb62568472844b12fc1d9842706aa089463d8c110d760bb45f2460b808e12fc21385390a9a153c04487cb0932050c6d6891e8987109c1aa8acd076612fc26d8d69090e126436f86430a72161c766862d0b362ebc28982ed0c19121e1d98ba888eb0ecc1aa8427037e1aec35b86491d9a0bdc6898468868f16041a3847514990f1673b8e7108ce36c216bc047135a055441183c90a4a0c04137851f0e2602647a642a1844e0f14290429186223ae2021c1670085086624284a70b1615fc23e851503b7129c2c3410f89a2274a083c52517d903be23185ab10962d746a240c58a5e3a7a021c0430472069c046860b043102ee45b82e1145501761a984bd0521016e2438b9280b310041c7404781de116c07780bb018a1c943948739101a043c08387ad0b3e1c6416d804700ba016c02c84551036109408e81db18720e346b080db12a6130c15085f305ad076e077872908aa206c05d80c501de1c943948739101a1eb40ed811d021e041c38c82db008e016c1c684f30bca17e439a862b1b151cd602d805918951ca623080ee8e4b118442240ef81760b6c07742bd8b1e1112062c0bb05b60314077c72901de0b943bd845d02221f42062c4611d862152056c0ad00c902ee05d80c50e7102ee06280bb057a04443cb42bd857a031422d880c8177352405d81a1062a1be415f84b50b061b64062885485930c545a782c78b1e0afa15ec0c501de03143d682e10e71031623080c51da60ca43d18047057a0b1c4ee83a300ba016c02c8c8305963102163c04700ba016c02c8a5105920b1c1d18c38857b031476983290f46011c39a87a5057a1c943bc47a39da61fa239aced30fd2011c76885a50b4e1e8c3d382e10e691e8e2818a5714a21e8a52bc9dd0f470e2c3d146318a6218c2528c31b00ba016c5b882c9058e358a4eec05d00b62dc44ee8e1e948b0c343d44a418b422ada4f1c4150b0d275e0b3816319f51ece2e1856083c71a4c0f18f4a86131ecc4f1834f13ad06665f5819915b100361f0804507320cec3668bab06b50026184800d001128c6039807919d511d623a8413068d286e1878302844b0ecc1124a199d061112506c6910c220d72505c5310ac5281e21c84370069280618e891693f716cc25849f1880a10824f6c8e505c6280a2e8c5d1199d0cbe096812f19510cb66b6813b1881019e01d806683330cbc1968198909b213425c495d882a25724f5c1550872040a4f3c07f177d1ace03a86b293cb06240c98d4e93bb0b2c6c049cb9cca13d470a49bf9d6620a229ac31303920b121b9c07704c23cd20ebc48f0ad20fe407383f2838f14d40eb81c706e518262c7842d085e3bcc304498588263b7c0188bd887e70fe42f083f2930302fc0d049698a0612f457e49338b3e30423b3c5cd0b961d9a462c01915a11166149876a83af075c27242eb85d61164499810b13d5075e28881d709d51d7e3af88c5022622124b1c451062e115c189894b92962e2c086810b13d1252e46688670226223223dc47b1379250e18e82f0927f255c6a7492d9b7a04ac6b64927945e1112490cde108f924364868d448fe7055c3f9490d889a2d6442547158b0615ec2c4858f0e29225e2c685830b12163c0da88969213055c24140ff81fe0572042c183010902d620280b48007135c0014907880e3c0238bc4010e2d1c2629b87088927124c77b46178a5e185a47ec5b713d923260678a40918700e458c488b82c62612434c52513010bce24382f28a4f149c50c48658b562b6a42cc5251675213e0398a308d0b0c5434248078922201a12bc19f04ad0ad615282b4909b12144a540fb803603ea421c0e516f50ede77a89fc81a303941db408581a20212414c18b158d0e0602a834107d60e02410c4791d592066140851916bd1efe3df85fe902f0b84408c31d08d517f62d285fd03de3c423c8c31719c511ae14f82d4852311ac14844718a6e11c2144c289141a35ec50387911396282c22b838b13e11e5640188c10645) (ReplayFast.packedGroup 6 0x12340368c75064a1f0c2b243e98b1e0fa23f0c0290fc10a462dd8290832b125c0ca4033894e00ca249c0e113e10d862bd8896824304841b042a1861e0a82216c0751461096e2168492841f17042de825d041e096a24dc18f09351bf647b86fc906714c435f482399720e74734481b961613fa217c58f085e10b436682c08ec31d8422748118b1e124c1f4c3e90cd1203601883d0900f129c179435d827e05aa00ac0150c420d721b7c36f176d1fa61498a0a800f392c7248e4d1b4e001c691477b852614c4189853d083e07243bd47e1861e00c400d86fd0443088406544a18942082217ac4c105e91a160e8868486e30ab44f54361862a0b2415f837106c219a23e8c7d9039e1f423eec43102a2218a3ecc31505891f4618a8669057d1f3e15382c2820b0a7c08247bf862614c429e81c90526107c3df825c8f2f12142bf87968f971a642a684728f8b24ec08a47c38c6214f47cf80b68f7f3a9c10247af873e0e8c65647ad8a8e17fc27f828300d60c8a3d3cedd094e1b623d2c48512111e8e2a484fe8f2f162c253892103b51d0e18b87428ef732f4102476d80a60602362c2970ed51a8e25584b889d70c541fe437b801e13ac273837b0a210d9e01a851106ce3bba044c4c1011118d6043852f0c6a075a282c5bb0a0918de043852f0d46075a31ac539118d18a623982048c1312142e741b7836e147a2cec05b146a191a21cc5250a7e158221bc43708720f440ab84808ab714bc0eb45558a5e1a6407382aa8aa717242b0442780462b3a098c5530aaa032a01ec03d02610f96537831d14590e360da822e868f28bc02343378a8214941a3879c812f0c742134023812e1174011413d8b4614c42a08a130ab5041610988328177050c21487968047008c45b4033895a0cda011c6090046042c4e64023958a025c228848d0c12165c2da86310eda0c342ce86bf0f1e1f944b98ab7154228ec566819b017612fc019842b12fa129c09f8d7b05e605ac5658a2b076218d431b811d004618a43228513027a0f941c682110076036c082895280672b345508ab702c22afc21483b30c1e04fc019811d1455183e362846e80670a94186860f025200cc1ea8cdd0f5e35323b6c0bb012e1824536877b08a22adc3b68a2a8f2f2e5c5ff46099456182448f809708a2165c56285b50c060b842828a6d156e27344b98d330cc619b440846099456247c04b848d0b6a18c41708597062a04843048ac50f522d3c686813f0a0a025c2288ab70eda29b21a3c347021d1dee09f81430ef62afa3cac42917491dee215897c8ef30984700476d863a250c5f7846a877b081c1de82028ec7081c1018051077b03ac037409b893a3a9c5b640978ec6164c04d8aa9012e16d428283bc8ecf039c053476381362aba17cc2f9021d011e0238a188eb3011c4f34739808e2fda39ac047140d18260238608838f011c0e34729808e1f0a239c04708e509be023826e8e4b011c3ac4719808e36b2389c0470ed91b4e02386d28dff011c4cd46b5808e1ad2288c0470a211bf60238a808deb011c5c745c5808e1712254c04709511ba602387628dc7011c3ee406b808e01aa334c0470cd11b360238ef28d4f011c45d469f808e2f82341c0470d3d19ae02386f4852b011c14a465d808e2e02321c047173d18ae02388068bcf011c3894571808e3aa2065c047019500d6023803488e3150411385708137179c17785e7012e11c404d860d90ba23fa2f3cd1f08e1026e2c985b50a0a011c22b8ab50fb20c442d18e991162179c04d8a268b3b16645224571821e161a282c4910622180c3c7800288e311c445b8111139911c656280970a0a16642da84910c06086400142ef8226043443e427f86aa22a204dc0470fb2124424c84a7095a026c55c419588e21ef40014097832a09fc04b42b1894e25f4158848085db10942ce84bd1821025e5578097032a129c24284630b56243204bc57105da06542da8ac50c1a180c17780470e8e129c04b460d808e1d1c25385730bcd0bbe4b98ab714562b34212831d05dd182e3538a8a8ae306e40ca42198b320c543c741b98a82129c0ed8219037216044348bb912f913b614f84c3897e109e109878885df12fc10982ee85db29b40ca827f894e1e520cac195098609fc5308aa905da0ef648d8d1f1382042c45542ed8a5e164c2da8f0d004227044b68a23121e198c7a28e6d0426094c556427f808e09fc0ca85a30b26130c297848f18ea2cc41768319066e23e446086730a822e043b34337808e2fe429782950aca150419b85c485db347c0ca427f832a09fc26142d58cba1f1213fc5b50b2600842978f0d1d8209fc176845705aa25bc55989c5157622bc17181bd084a167414e84bd0dc50b562978ec10b6a164c0108f0d05aa0ef4213845709da04444598201115913b62768890877b044443642d5884e14bc76085b51e1a272443e84bd08ae26ac4e1829f063a167c17086ff0cde0b52176c9c7022222c213fca6714ca25944db8a69084e12f450884570db6298a0cac195155d072e1188b0b04fe16ca0caca6d098606541768571158a072c55f852f139a25cc56681bd042611b41a68e9f077a020c1d887f110822e122b8c5b50a5e3c34282c91f021a22da176c04717f214bc2a0856505da285c0dc41958986123c2da8631032a072e4e68113123d0656297809f032a))) (q (q (ReplayFast.packedGroup 6 0x13542b0851503ad082e0e888090b1a0b0209dc13b08c2017409d823901360c3419285990eca0eb40f88455039e0ae42d782c883e30b04153820a8277017411c809b0b960d2c09d837d17220744105413b88ba017404d85cb047204ec462834b0e0e082c2cc85c1145e0ae436984510b5d04ee0e882d1056904e62cc86d30581017602e809b0b9a0c5418982390276118409c413b8d323b2c14b8f4b049a028400e820a8273026c18a830d064a0c4c11c84eb00ba04e43b285cb027615a422a8129075e34740fa81f111e60efc192832713be23da0f8ce4f09c2387c6c082cb146504ee49580a68273017422f81f080bb13ac11c809b062a0c342e685cb02723b442d385810b061114160805d06c204ec6748e9e82770c9416782f504fe391c659813b117109fe13f812901ed0bd61cd83a319650b3e7348e4f104632e409d827f915609fc458405d80ba0f9209cc09b061a0c5418981f1084e172c09c8e9f1e96048a09cc4270eca0c941678f4b058e3aac09c42cf884e1d94192839c857b0b1c21341399a5a391c6e0813905e907c604d830d064a0c542e681f100fa01ec05c87650ea606845f542b58bb624ac037820a8473026c1868325059e08e422a876502520ad41d6832e856b08e404d85cb0ad2115409482cf061a1d9419282b503f60cba15ac2c1118e0eba11cc09b061a0c4c18a85cb056a08e41c182bc887b0144037438383a2073c1be83830682075a15ec53f059e3c44160837d0b1e160c15482bd03ad08e604d830d062a0c4c167853f056a1d9419285cb09d6109c1ce8f4b018a08e41b0c1fb0ad108e63b28325058e391c1608361162608e40868942856b026c167830d0eca0c942e5843d06960c4c186853f059e0c542e685cb056a07442b084270a721144094893f11ca23bc44c887909da229215ac4510a7e3c4415a82c103ae163c1548127121203dc05d443d81360b3c1868765064a1734275842703e20a6405c800f05b2208a11cc87911ca22fc1a8823886970144495806e825f24b409c812f1a950cb64d48b45152a189452e42f582d2219a02ec5230a76209c15d805d04d10b165ae86f10c8d0af623187f31e921d8215ac0810582204407d4299857a0b020f8c42f088904ce2918353057504865438213133d03ee05786190b39026e09982b50b320c94162809b0f5215f47688765187e0b3204dc2c503a20724099832d01f612442cc878f039e0c9404d846102421d940f882bf106e2ed43e8813f11e603dc0fd85670a720c943b280f705320eb41a583b1077e0c9c21e82f5167910f63b284c3087a0d5425e8aed14e625fc519847702090efe723812f1af10d0e2c48a7285930b341d78343166907c604d84610eca0b140e881c9065a03ec19282bf032207c4197409b82660b140e881c9065a03ec04d8ed10b060afa04dc3250eca118c164809b065f03dc479432d88aa04cc24885990f1e115c3b28325065a14bc3d48bf906ca02dc16687d1077e3a9c5bc432d858a04cc15f81cf039212442c182a909463b745da40f7865e0cb2003cb771ada369c07b8006847338cc6f982391a59128e25187dc8be303241944589946625fc3128aec8697163c1a544e19a6239ac1f08e6889872c3c53b84c313110fee65c83a11cd50b1e16383fb160d11de23b859f1465082e1058731040d0fee1a7835315d10b1e1a8835315ad05e63ba82130f9104ce099846111e605e449940fb81f6049a0bcc45b02670b140e482c712420b140e880bf05fe3a9c1fd80eb121a04cc16781790be104ce37c885d058a166409984e10f4904ce37c8427058a16243b281328b1303ec7a442c78df20b1a2a1c48d09710b1e19282c70172068438e42c791be0b1c2c482bf0b063b44363858f0b06150c231460986a611b22c4c2bf0b063b4415f82a9058e118c7a482bf0b0616242c782c5064a166401684e10c1203fc3d2c7a919c22fac43346098946113a1b2c5b90c110b1e3e1848d064a1664228845d058a0afc16381c303a2073c2c782a90dc60d9421381270f4a1e3c3b280bb127f0cbc3a783a118811c763dc807b00fa00b42708beb0e3904ce49f8953073e35f40998dc2904f14ec28185228a7f1f0429f882692a70e7c725494385c2245249fcd811b8a04cc72740bb91de219c46c88e1114a239445f80bb10f124ee4a4810d161d24ce589810d12990bd64cf82f5150d0f1e1e38a52844b167c112492185b20b122dec3991b0916de1a8835312ed0fee2df85b90b7a16dc05b85f507f51b1e3638f48923f119c664491d826e24fa47bc941021a2c1a1cec91d073a23da48ece67074232ca48cc0310705243661882c491ff193c46b8a9291f3255c6254495823a125247bc399196d225e44b8c80858f0b1c22248c783ea064245dc4f309de385a44bc3a11c2122462e985ae87f70fec3274245848a304a436cd010f0d1ebe66485d118c2119c58b43e98f5e21b21b2c36507d121b665783a11cbd0d2e2c6834a90c70a142d94501862e140242ecb57057d00ae298807f00f600ac12c45eb81b601920e0c5eb0381215623985649097105423945558aaa15c21f4c3e9057d1f161aa84868a03125c28087c4908b3b1c602463188e61a62306c5b50c610bbe177860c90831eec32e473184ee07aa275c52d1d2507562cc84ea838f075439881c68f8714c414983130b2e) (ReplayFast.packedGroup 6 0x7402e860b008d0186191879c80b7048459e404781fa347c06c8047003a14d4030404788b61234306801d08ba094c06c80bb00b63384023858301fe04a415a802d03f60b6405e8323025e06645008914808f016c0e781c301b2007422e8253091a183405d85b5057e172c1b080f7088a011c2c082b50f7200b207bc01d057e172c1b081c3017628bc4628139024e00b4057834d0fd606ec05d87bb093a06ac2b0874f112209fc07b80fb0dbe1b9c7a2862d0cb20d0c08c8147063a0ccc1ee824312cd016e246801d05820a642c182a700b61d8a06cc20b003b339408e801d0b32054415280d908621e5c60240d982a20a9418680b1023a00742cc873703a204ec344815d02b21b343528a8b0956095c21980d9109904ee0a88737027604720aec4351089054608e860b0039046650e8a4f12c2292c5ff8a58814f0a4c298853d020e1dfc38a401d99ca029c00e8315023a046439b81430585046600e80a7023a129c18a811903f218ac2b34143894e05442c7858304dd03ee26f8835097a2d02053c01d062a04742488837014e0a9439b81c303f208640558567060618ac75085c481df04dc77140a7803a0c54248883705ca03bc0e181d1039e07f45da8edd0062050c1c280a681df007418a8491023a0b0c2c182a91dba0ad40bd401d8ef6007202dc1eb0fa6218a00ec0fb05ca047400e80b1061a0a9439b81290386073c0fe813b00b605741b88735090a129c23e80ef0dfe0eba0aec68902b2057c053c3af08c5016e18682a50e6e1a240e181cf0162057409480b1023a016c0538341100d05760ac8143891a116c1a3401d85ca03ec08e801d01fa01861298061017503f60dc843b094e12144c08437056211f4406815680c3094c07e894900c224c207ec19b021a24ec57f898915ae29dc25783b30286022c30740a98afe21a2030c10d122a251c49289411272245c112893c803b0b9407d811d003a075405480ba8087307c0968cd2803b03ec246801d024e03f422d8926803b0b9407d81d5023a02a4246801d0086070c0e781fd08b6008c030809b001e011c517815d0409018608e80fb03aa02a4172804303fa116c01187eb056e07bc0fc81c3091a16d42cc89810482048c4628a2f03be1b4c2b385d300c209fa0efc1fd023a0b940118a2f02ba12d435087af025a0e846c54043891a03ec0ea811d003a16d4172859900860b0c2c7858301fe116c1c68023056a077c102c22d03360e7c4eb8d9883bf026c0ff81f70e7e0ae42b384b912c2066c35e82de808700742e5877f08b6008c02181df040a08b64a385031281081622d8023040a3bf41cd8ae0840b0b14517815d0746313a0efc09b03fe0872021c023045a12344c0820504821604222849d096a23143838a2f0ad219ac0f5815d04fe010c030c503151a2d045978a5515d630044d140438d420fec3d78061025a356466f8d6b0086351a07dc1d11012132c08e852d0efe07ac09484bb03be0b9439b80fb059221e444c88eb11b2233447788a50b3e109414f86fb0c490b264048bb70a5a15fc2c6858b0f2e3bf40818205058a026c00786e908c50b161d6834a840b1b640d080b90e5103ee404858d0b162edc29682d106de0d2c1028797052e3bf4081851106f61cf40d0809a8153016c253845b01f5029e39b83710d99007667087671e96029c0548205017a00740f540fb81f60bca15cc91511f6125449c42b5896a1b620f0c1e11dda16ca13fcae916562a1c5278b3d1802267a137c7a712f908be28e851f09a20f3a10bc3230b6507c6091802283bb0a5c38941d783da158a0a6c1d7029900d601a83cd04dd075e2c586d083ab149410b811c838f150419b8586827707e4083411d827604744ec81c70f7d04ee02e82e5027604740e881df0eca14b42ed89d9176e0c9411786850c6e33b44d4894d0d722bbc0458d10823b047409d805d05ca1d9208ec13b064a0174172811d0a621f0c0ea81c8823b04ec192805d05ca0b6c54a88f3167e29744d4811d0922075410c852f0d720cb45a28aef0cf219ec338864908d62e145ff8b290762077208ec05d05ca2974479813b152a0b6c4a6811d0d720cb45a286790cf619c4324846b170a2ca41d881d703bb2d5459b411d80ba0b94479894d1352297409d8a95064a0b6c0ee8aef0116075c59b810d1626114402d811d19da0b1466d41dd8a4a23cc4a6819b14ba0b6c24781d7166e0f245d083f31d4a047407281291a95075e0a1810d05e22c4c33c84510ce211ac59441d583aa0b340ff8568839324cc479413b8392075c13f82b5054a0c340ee80c9027607c43e742b58a4a017478f873684ff01743eb827f056a07e42b342b583ae0a9418680b10f9e1fbc09d862884ff0c342cc85530f1d09f60018b3e83af072418682a503ae152c354843916be1cda0ebc7e908720a9418681d701621e8c12dc4730acd07260e48736847309f440d41f196be1aa20ebc1e90bbe1aa2059c4cd17ba02cc27c41af882e12c209dc0c90be22b5208ecb2911e6047452e409b923a23e202ec09b06260c542e685cb00ba082c09d81af0d320db41af829707e6020433482c103f6118418683250eca1154094832e835f017411c809b06260c542e581af06960e0c0f841af88ba0174105813b06ee096c11c809b06260c542e085cb0b3211445fc85af085e19a42c882c1035e)) (q (ReplayFast.packedGroup 6 0x3c4c70987170892111c0938d5a809703ac6db8e15001e02440a28d0903f637441f0804b0d160cec31f404b87c203540254145880a100c70b84a91c25024668483e1008a03547048203080210743568f41012208cc11b8e010ed60762075c0eb0256356a025c6af0835005670a803907b20294119804b03f6092400a8dd11c020d541ab81a70381012e70482030552092c3bc401583f609246e88e01009613640d3801481f301d470482030552107413282610d5a382c7008f15035a092c37585dc81d738540758137190238445dd84470072033434b8e0d1c260e6c07c40eb826e320401c80cd1c1a03ac00d806f1c221bc47098145025103ae01c80cd1c1a3dac70980eb1c22049c0a2c397088e03e638b8f310d5e196a075c039019a065c16c8ea7003a05dc70a8dd11ed6383426c81270092111c137833b073620941778a0c819b0eb402883bd03f60aca046c07304521cbc1198e17011a09cc79c40bf8c02230a05ec675011d017e0968c808073384406680bd1a12017c0748db7007238341f080f9055900e602f80e91b6e03ac70480bd1a1201cc70884010072033405f816507b20f74707834114b60b4c2328d9d0306222c0a5862f1c2e0514196877882cb017c05e8d0901d236dc708840105ea033420d80f98d5a3d0428b40e3888e1c5a02fc039017a017c042c4b51b6d017e6848c811c22100417a80cd032e017c17986410d5e038c706841b010a0f641ee8d9d1546383a071c40107c2107205ec2f501c603946408db705e63dc4708840105ea0334538409392f6383a01cce13061a34240498db701d200e41818e0e807303a46408039062a384420182f50dc203b470480e9190201cc708840305ea033405f83d907c20cb47068e01068209841e88509017a3cf432a8f650c36063c18940bd846e098410d8bc70346374437f83070562063c0c98d9d01f2356a049c0731c220bd40cc83151c22100c17a8327190203ac704826504c2382c70083050d5e1ab47988b671e82024c707833f07ba261c3d583b9089236742328d5b06023baa049ce11019a02f428c832d0eae37440d68b5f0e5e08cc180816501250cb61ec83e112ba0d0470643279c22100c17a80cd0bd2017e02f819705ea17ec17988c8862b385c18a8e0901d632040768db705ea384432d86af0bf604dc464431580e6384420182f5019a099c24986ab0cfe1acc0c983139b3a2d746ad430d81ce038c10443078bf6230a0b2c1651b390c1617a8e11019a1082181cc810072384420182f517310bf60b4861d12010bd6708839f1c290bce6db813719010bc6239821c85cb16942d68462842f0bbc455891b021627020e6c69f0eb227ea0aac497062e14046718585039904be0978947003a0b94504412f825e2a3418885bb0922303459c81550af614120aacb43025e2a342dd83110922303459c8ce51092085c18180ab02a9085e17887b30a09055600e8a09025e2a342dd83110922303459c8ce5134606f40aa82e717621412097cce5168600745048155025e2ce417e81350cc63d144d182e914aa39b4312820d168221a4292857f0efe0182097c52d1686268c00e8a0905d2055452a877f0bb608a40978b410426189433c867b0cca192409a81bb101212ec2bf850f0a72085a178c5d70c55055600e8660806b055401a42e5821623aa16fc0d70e050b5e73184491aed0b4e23c89d28297059c02080f500ea103c13381451eca18bc7a0814b011e11941ec83ce8207162c2c6810284c7098c11d80730802197a0f2c1e50b7a362a0f2c39b073e360a0d9c1e503661aa2168c01d141d0b3e03b8830859739641ee8d2885930b2400e89c285932adc22e8aa5022222b205cc01901710b1601d806485871a9c18542c1810214b43b5884b0ac1081617384a0815706b424882c10b760c4460681d90eda067c055807f0a4a1e3c10287130aed08162928204858306b4114868d0fd61514292856283b306b400e81d8857f0dac08a42b9864a02da15bc3d308920ce215ac01d05cd0ac60698372855f0ffc1ed869a855b0e6438742a981c2197c787823307b21102153cf1b1e26112420683071ea50a9601188b88543006c48c429f8b460ad214cc2790d8509fe5c6887884df103470942579092207c1c587e682f305e4429424d853a1e22121c52d0bb60de41b342418dc60fe2116c9b110d108961a989d084331a64105c37d024503de07b8b42836f0f0c0db42058a3215820efc67703bd07c60ec81ad0dd907be39289e283bf37dc16941d596ba3d24156830483a3113c23141cf87921484150858b05ad072e2a086a48387022c1d98d3a836b13441e3419981be1b520afc1610ebd05766038efe82a30abc67c414780fa02042404143882a190a09dc1bf0eba1d7c4304139803211ca097c541098d048613483e5071614ea08ec48508fd046647083b3117d03fe5748b2b07662cf2054c227015211c207dc5590aae032a058c08b0766343a035c5b5036a072a00ec0fb003a0474058806a81fb17cc40b40fb823a142c00ec01d023903de4158ace81b314bc2a08a1310a9029e126856880bb0a5c2b2401d803a011e0438bf90f95007600e86f9003a017400e80a7008d02e605c806e81770ebc0f84047808e007405d81cf09220c5415f8bb50552050c76e40bb803a1f6402340a7814e1f8a023c01d0df2) (ReplayFast.packedGroup 6 0x61401f401b9c2600540088d0900aa384400d800d003e320401d80d700ca17dc30086230bf600fc0c18124807f01ec0048e0f080e01e401c867f04be02d40658e09082e385c1678e010096107200fc039019a005670680150012383c203800d1c22037c1ed80eb083632043568f410a2e3a9c684401b8012383c223844d130e01a46ad4015802a38340048e0f001a118470883db0c2e22fa00ac3970012383c19f8407001a00e41d68e111902385406f803b00ca003c04885f71e260e4445d85e71c16061c13587591c01002600a8db700123424008c1690031002600a8db7001236740c18075009a007c70883d9002238340408039017a0e6420080df1e1d002600f83ef07da2f0c5e28171009a00e4040803f0196097c23c8e11002238341cc8401002a36dc06f800d13063a7477e8d5b0036061400480a1088e1f8419084b0807f007c70880111c1a0e6420080151b6e037c1ec800d1c2600fc0c4819d0836058c3578d9d1e62051438b404d803e38440088e0d0732100400a8db701be0f6400684130782384c01f8189033a106c0b081630d5636741538b891ab5007e00a8db7002238340068e1101be007c209804c803f384400a8db700223834027801f088e11346ad840107322094034ceb31201007e02780151786007c640869308820c5c259876909d211e446b401f801a3844200804f002a36dc04080390196097c0348d9d08f20b4c258864f0062007c1a480fb1dba2514052406980ea060c0b182de809f00546db8e1101be0044706800d009b384c0c4803f033a05843498c81074e01a432d403f8c7a038c01f800d1c260a9c078403f8022004c70640159c2200340088e0d002a320447a86010c4617ec06d808d01aa342401f8d5b024e2eec00d8d9d00ea01340c78192809b10040088e0d010200e479a825f0196105470b82cf04ce38041568e0900970f64124403f811a059400680111c1a005464088f50bee3c6c7a98192802b035468480111c1a020401c804d00de0e5c70a833b0802005402580bf072222ec20a86b5007e382c78d804f1c120384132828b04663a047a58d9d02c2063407c404f8102003401c804f0952356c7a98e12807f0cec34386ab007d005601c80d51a12013403784010022383419d839707b203446ce807501ea00540c7818b1c261bc46ad40a3807201347068049001a1c5c02583d90146034405281611b3a216c07a88d306aa045a046c0111c1a003407185f711ea023464040e3888e00447068f130e2d023622380d51a120044706800d009a3a9c1cb8e1506761c5c200804b07b203446ce807501ea023400a8d5b031e113470940d58022383407184471c2203541f0871708020e6474d40e381c636740b38018832f0e6c70a40e39776356c25a8e1301e60044706800d1c220e642008f530892189c7b48824802300340718d090022384400c80d502d2059c6db8d9d093a320444b82c50bee2eec6ad82a7032712d4709416581e603d46ad812597763672071c05500720fac051883f06822f142488743166902fe07980f51ab636740718bba803338440208401017e38341f08399003102fe05f8e1101aa00346408897119218043118401084100461a084470102003401c807302ca0e5c1d68c811c22385406d88c9080202442fb86af1e260e3c1c980111176065c20a8d5b089a384c09289a682cb38440b2819319010596223834102ca0354006804100ca180431184010bee3c4c1c78011032e356c2268e1300e6020401c81a7082a032c092c6b504be049470541a78802111c006804101aa01942fb8f130726066645d8e14832f00342f18eb1080220a47a98d9d1c263e1c1694193807210f20b2c0390297033444b414981e6112424f8f52828b111c2248bbb1ab5047e1f8837c81e304a46ad40eb91ea3dec157409387b20fac04940dd8316003478d811f0cfe18140a4825f063e0ba41918e0a817f00e406640bd84be032a034c0df001a01a435740b5807203741328e170bce382a048cc81001a01a2046c9bf0e2d00962968653004a3b4c20b8c1506e9017e209837480970cec3488f310c221abc01fc63f1ba207ec70480e1055900a640288d0801b3844025800d190200ec44b80db080215aa006c00d01d636dc0b68d9d01ea05cc0ba8161080200e45e18bc51d4e01341cb80291ab6033470684b51c26173c224871709363cc423386af1c1e18541f7824f1c1100a6006804d00720504094400d801a38340148d5b0072033402f4029825234240758db700822d746ce8167007e3d2401481450036111c06a8039011a383c5ba839700de225a046c0eb1b6e01045ae8d9d02ce3d24078802f00720244705818d0eee380413a808d03aa0682048cf49005209e433585f10b5607ba027c27b082a269a025c0eb008b36dc01c81a0807f003470680eb1b6e1274104401981aa02f2006c00d00270e9470a400d9a120f84022834d001a004c00c803f0102383c1fa833d06b200740888782807f32041f080d501d636dc0a28be3007d00660068c811a12188405f4013801a32047048d09060e0f84303869d0d5e13c43ab80b5046608dc6e88e171c0206b440c82810456383c2848704801b34241f080450096006400d804f1ba2385426c800d1c121d5c2218607002625e2006c3e1008a03ac6db833b001a0d6c45d86870952)))) (q (q (ReplayFast.packedGroup 6 0x135c5b1806700ca39ec6e58d3b0136361c4f2805e80cf115c093406596c601941d180670352141a032cb6318ce331c6158c45031204ac02fc44905f901660288015003a1174012800d000e357c091821680a30074003800d1abe12e4246894a809f046447740398ff2139a012c015001a0014003852d06c2139c5db84c900a2150c1bf4015801a001c2308d5f08b600744a5400d806a14b42b0876b082e09ec00a855d181e13140f68f2f0019005600a852d0ac21b14003845b003a171403e807b02ee1c8a00ac005006a235c29685610ad2105c1498025002a12ac239811500f6013a012c52d0ac2105c2b4800508ba00940fc81390795005629685690ac2105c00a87df04ae11ca00ac52d001b06bc2b04005800e001421d867317f200d42968554800b001c33980350a5a00142308653004a244420b85fd0ab900160028115057e00542994005806a001460784590a5a003432583790141003600280070ce600d42968c0f091e017c1fc4005800e19cc5fc848f006a14b400683f9018a0aac1a08821000a15c4770876517d62532006c52d014d001e2968569007207b40fc801f00b2158448884b5000e1654032874d0c8618ac50b85490019019625b852d0ad200e40fc801f03f60ed460681d3006a091422c801d00b203b42b08911096a001c18c89810e721ad44d3874b06160b0c272858f0b060d8c1b481d080b314b42b484b7096a001c01c8bf9028e00740fc844b001e020403d807d1cc2397c72c8dab0596119c3f6404f801e1dd43a988530ffa070c41740078a5a013c27286530ad2001c78380b7082a17d2003c01f0a5a013c272849d096e12d4230856901da24443298457007200d42ca86f304a23d447698c1502520dd419481a1082a0fa40b0874d02de0f94003404f807214b42bf8f1f1da100e6296856901da068402c88090b0a14b425b86f308ae118400e84b50b2a116409486530a722edc24e834d181e12ec2c5845d006a1d340b7829f064a040c08e804f048601a4032806b007223c40888b1080730a6c01c8a75193a2a1201cc31d012e00e44ba406b8512223c4de801312b5019603289b480d30c9416482690071019651f8a1f053a044468b889480b314b43b5801d0ca600d460780ed051e06842ca874d052620242bf84bb096a01942a6811511e6116c02c40658a72157432185750f36214c3e481790636093202ccb130222283a027c0c101861572026c8bf146e219a01ac76b05821c440ee823e805722ec4e54005805600142978489079205342b684d30a3e00d438980991d49001600284890a5e00ac2dc804d001611e402785c70af63ada027c5b9091214bc1e0808105e2173a026c5991d7d00ae00283c100fe18c2002c52f1e9a1224015852f000a0a441f9852f000a12242dc85cf01ce0872002c52f000a3d32022c52f0ac500162bc80050056122429786d707e500ae297830f008a0a4c015825d04aa02743ac8564805701342978489061e16e42e78c0d0e120114015824b1e9900ae149857b061e00ac2978259143602742f38564809b0f0404082950d3101162448147008a12242dc830f0a5e300c23e4045839e1c24005401f85b6011400f88991da6226a00fc045003a0b7400f404585b60104769801d05c20b8c4da4041803a053a01fcea7030100e61fd839f074632da00fc2db029e3b442d1888e8037168c5b088871102076c4428253010e0a2423a887e8033118443e40158a5a3472009c81717de1892008c1ab050a075a006c12f0eca2c9c727400980260024707800d1c220bd44c38f690c020044640803b0bd5004600a8161003234240088db705ea05b40ba81730bda00247078013130e1a447788e110072050424e80a31c29005600880448027111c09480111b6e356c00984490325004e00a80131ab603cc0048e0f067e101c0088db700f2007c4c3803f0c3e2d9c7a0890707761194284801b1c26119c6ce804d02c205b46848041011e034c04a85e51c1208cc0d182110f263802026c0111b6e0e5c347815880970c043da403f8012383c6ad8013003e0cfc203839501e6003401c8f5310522e8c7098d9d1c1601f42f38198803f03cc0048e0f067e101c006803917861a4434a8b671d620eec7a98829174614247098d9d1c1601f42f38ce702020cac18085d500d500566ad80091c1e0034640803b003e225c00a8986803f356c2248e130037004404240158d2a3da47588601015a1f32009cd5b1c220f640048e0f002236dc1ee83db1a12383402a884301a205846ce801301b6127464040138012383c20380111b6e01e4006849d1902225c01d806501ba17da008c00d007200540c48e110022037c68480131c1a007c1ec8b7b02c2067400d8640803f00fc00dc01b0022342400f8ea7112d007e0048e0f067e3cc4708801f00b100fe70880df0012383c3578ea28027004468480151c2200247078409031200341ed80eb1902004c1a680df08361ac4309819d02c2078a00dc397007e006c706403f8012383c19f80151c22037c20483db08361abc00f8f3100b1006e1cb80111a12005470880df0312003401c83ad01221904357801b0339007e2238015089203c200dc16101262dea00ac0150036065c706401b8072052c00ac00d1c26007c640803b01ae019430086230bee17ec00a8e110022342402a801b1ab6) (q (ReplayFast.packedGroup 6 0x23bc02784bf0226343c466835108b622da01ac053003a0014672827f092223cc00388150e7a01540838059062200dc055803480b323cc00588e103962364214801d000a09fc4728007102a006c2a8829d026a0b540974055800200740028ce510f22394003881511de000c006801a80a700740028ce504fe21e447288f3001623840038815117e00f447780490006006a024c135120a2ffa01ecce510f2001447288f30016238400e80070073072c46c84290aa22264100812e806f1e3c15a8bb0806b00d41888497052e0a3c01b805300ae3b2a01bc1b50a521bf40f886a707861a0a01ac29319e9000601a845d006a01d403c80390c663b340008b8308de10a422b87fe8003007401b80010e921e2c089880080730074000807500e600e40b5804903361cb201cc01d0e821d14088871a806f000401b800b0ea900de01a845d0016204c089801d0f3d00d602f80010ea201d4039803d0d9e18ec0b5819b0e75000603a80790002124401a86571d9a3d143168039006e20b43e38b830622203c2cb80050f1e20e45ad88508073000402c4035800200e43b9807300ee001441c87f1006900e600080590002019c3fd806500f201cc41680550d961914324803910a2106441c83e706a20d543c087e4807300045ad803880cf01942dd8001191a01cc03b809f02aa20e4033882d00aa1b2c3248b5b10a2089c5b4860280cf027c03881531d8a10b442783c10441019600087c7000200dc33e865100aa017e41680598016215a02ac001007b01d403c8b830079014609983e48003000402a404b80162c12000c31711fa012c00e8000809701e403980770b7616e4198804b16d601445b7404b86623d7c2dc85bb013e3c5c02c804b046202dc064864e80b30cc403c807717b60f5c4c28bde80ab01e4039807700aa0cc40ad8b6b17b63c5c4c28d5e80ab0074230845d08ae0004188805900aa1e1202cc07500f201643be80050f1a0d4c41e878b00161e7a02cc11100e601dc38f872709f619ec10f87f1000a1cca02ac72d0ffe1edc27d86790ce2205c3d0405197ce3b7a000c0010abd0126089810d000d00f6237880f0852114440e4039800a20e201bc4fb006b00743cc40318b760ae2016c46b03be19ba014c15d1a65009613d82988037229445384610022002c44f800511420074003801b04a6005444e88a3037a182200dc45d114900560088ce5002a14bc292886f10ee12fc4358457053621cc2d08025182e006a012c6b70bde109400dc45d10e100560088ce508ae21cc00a838b10e900566728ec110f5004600282a4801b06f425f829d042604d438084cf0cce198c024821f0c923d143f8823d0a1e144c38680d302ce0f7c139840b031a3cea005c4a71af610ec3a384a7000a002c22e884708c21fd440186b50cd6008c0748218801706e42538485003a04bc006801503b600442c0847d00160c8c141804105ce006627a8008802b003400e87470a9a0a1c2e2866b01d20812008c01d0372129c24285b90d4a076c2c0857308fa25f40058bbb17721bdc50b832301920b9c0d080110082180c16b87d51325003600e81b90e8e129c24285750bb200342c0854d0a9e11f44be86430016055c018869907a1003607684a7090a15d42ec858104f611f420a800c802305b4420400d8e8e129c39c86b5125e25f2003c88f111a001c444845d0a8e006a003c88d0032223422b838b1105001600280070ed610ec0068c0f098a00442c081ed09f900460038005090a1dac25c84a50da211ca006c005090a001c01a852d097212941ba400580a21174028852d007a202408d8011002a014402c802508ae001401a80af00be00e408d805505920e8c006802911aa13cc643400d802a014402c8007001a009422b8005006a02bc75d805f007200dc08d805505920e8c5c8802d09e613bc037812b18c500de2df85c11dbe00dc0bd801d02be24d201cc025001a0adc02a8005006a0164057834d00a2009408d806507460e7c1c5802d11d2237445e83e307661124622402d802a014402c852d007a00e408d800506fe00940038595005a00742d8806705f5019600a805100b214b401e8039023600141bf8055069a009400380350b2a0194016801d0b62085c033c74d13e9019603288b3115622d426084ef0fee143202ac005006a0164057834d00a2115c0128015001a001c08d845d00be026c02a85d100d201940338e7a80d30e2c1d088e911ba22f41f183b300cf11246c3405580aa0b2202fcebb00cd015604d802911aa39ec6e58d87071206240a44043842e0bec1c5885e807b001402c805108ae005422e8ebb024e135c01a8007000a003400a802500a2115c262805909c611742ca85850b1a15fc5a5805500be00f4034806b026e0e8c10a804280d7017c01a8007000a003400a802500a2115c26584c500b2138c22e85950b0a16342bf8b4b00aa00f4034806b09e613bc037812b18c61cac636406f989a1cac61c406b80a200542bf801d00b2117400285950b0a16345a58ebb098a001c29682fb0e9a3b740e24069805201941c588e911ba0ecc45e4065915e22d41d988a8807b026c01485d100ca373c6a08d8d007a37fa032c9e50892019201ec1690079019666f8d4f1ab205a41fb405f80a200542bf805908ba00142ca85850b1a2d2c02a8ebb006a02bc012800d000e) (ReplayFast.packedGroup 6 0xa2440a8017134a00240de81350cc619b401a8053006a00f4548801d0512205400b89a5001206f409a86630cda12440cf86a30089014e54888530dea0116592881714b100f62488055000a000c0044039885600ba012c52b044615141174023803a281200bc5b50139002659f801d14060024034894080130ad400e803d00122a1c012807f002e00e458e80ff006a008c5278129021100262da809d05d2182c0048a4f133e0ba401a8b1d0026011459e4009807a0ba40118a4f056a014c58e85ab0396078402d80ff001238ba029c31d133e0ba401a801d1406004c40b8b3d0cde028c33b857f045901162a08045051e01d406c404b8a5e014a01cc311092202542dd809700aa108c22a8451007100ce2ff85750b6604bc24c8539011100962928076801b003405b8461014d003605584ad08c202e40068025048d00362308ed303fa3a9c05b805f0022117467280bd006600342db80bf1c8a37f469f804b088607dc0d28e26809702dc02f8461002211741a783df00b239e4293804a817f118405dc39b002100360198461002202dc7538ed303fa02f402f80ab0932115c672800b005e39d44a8800d000a159c2a3898f07162672006c503020e159c2a389a107c60032019c45708c2004405b80ab096a02ec1cc8033073e3b4c0fe8ea7002234dc6fc80df1da607dc0948e2103ca061413140bd817a0e64019839f1a6e08ec6fc40bd817a0e6c7208df5047634d205ece451bfa08ec69f40bb817637341cd8dc681770e641cf8dc8816f017c230845d016b00141be405f8b46017a055c0051182168c22e84611662017c1be80ab017615a405c85c90e323aac25c40af98b2119c65d40ad862e060202bc37d00ae0a842478537048102ae05581ff1da502ae230845d06fa029e091801080d7002c0354033873e390a004c009006501ce0048072814b002420840a38012071a050c00906c902760048602813300243de409780121ea204ac0090f1d024600489f480430024010407980120d1203bc0090e9901b600483fc80cb00243b74055801201b2029c0090b9d01362a08586805f0074017804d000a27da026c07900a500be002802f08ba014a017c053009a0194017811115f500be029804d00ca00ba029c009009a16d4029860300ed014e59b801d13fa0244541829d000a2cac4cc81bd00a62b9402a8351012a133c1468b330a0615440974095803a0eda049c0090a0902460048077000a1414595408d86a2021622d801080ff0024746405380fe2a0c01a8009009a007400f80770b6a00844cc805308a22c5c4fe8005165606f409a86630cda205c525407f801201dc0ca8271165501de03b802f00ee01e401a407b86a6004203bc07b021601dc00e89fc80f701dc49e407980ca013203bc07908ba01da03cc01d120611740af407782160444494402f800a236a011c01d13d900265ea80090b863b045e080230b26013a011c5930b2e2c4a004c02f0046164c2cc81ff029e2fd400484f3025d00be0118593025e00bc2c9804100ee01e40fc84f3175901e6279800880ef2ef40fc8bf4805f06ec36e8206804707cc0fa82770b2601045a981eb005e3d245bf812d00690046002801d0046273c01180770022044422e8ab080ef00142134059960e115c583846100b2008c581838b15e101d62948557036d01ce38c8d5f082a0d1460540718a5e123c00581cb0d4619746bf406f84a601cc03785a30b5615cc027801d136627cc1448ce512b201c4485810d006901c674689bb002600d2037c5a30b5204bc00280710b56002c3ad8073003a166c03a89b313e6280c4fe8bcb0512276c1d98ce512b204144dd8ebd0d761adc0018645194a01ba03ac5a3009e01ce002801d0b4615cc2da80730c06252a039c5a30b5204bc0058aff147a16ac57b801d13d22c1c25e826d0cc6243c4c44071897a130459e406f9282242c49c8795122900ce00e85b502a20f52006cb23001a002c097806f00662b72037cb23025e002c58a800d027a2c8423a845d15e500364c88005163604bc2c9801d13de290c48786631e8a0034590862514f62354282810b126d00361298b2280030004006406b895a0732034c10b0069019e3d883510449019622e85a309ae019402a83971da207fc02f820a80cb007403389af003a019c03280550d3201a44b489d480d31b9432686df1e8a339400e806712aa01542c9869904a6275414483510c4a26e422e850502762782033c05500ca339403481bd08ae019a034cce500aa0194281825300d2265c6d0895e80d301540328503097a00dc449811108ba28e2032c8cb003a27e403288cb148d019614d88cb1da60b6c1298ce500aa2cb44ca81bd0d32019426740678716263201bc1bd1812248a019c5a3166200cc09e803717f22304065406586a22b8a02fcb3117f218c202cc5a31da2151c27f81f30acd015602680050046118422d805395fe00744fe804f822200d2026cb3711c6117400e89ff02222c0201ec00b167d00e600282bd062212440018b0710762ba407f8b2b037e20f435d813f0c8a0f9c041817d033e118c37a827c806b339401a40378a6202746bf4035806a0014472801d000e205413f8037007a23bc44c84bf1226199c3248634806f0074002887911ca23cc00588e1000e00e401a804d117e0074002827f10ce2394479800b000e))) (q (q (ReplayFast.packedGroup 6 0x9e266803f026213da010c19f007e013c029800506fa1c2c010802f026202640594021804e0df4010809f00ae083a017c053000a013c1be804b00c600ba025c03f00a60014027837d003a12dc25a804b00ca016c0bf80771d4a03240f485c1012213f42c58720809705bc0298005009e0df41508edf0095016e0298005009e0df438584b7096a016c032c5cb023e05fa02dc05b00da05fc031c3810055016e2e08073010d00be07280630bc1005e00b802e808f011c02d4033813e02b2006c01d00a60034007c00b05d50036006801f00c9003600f804f001e3a9c05c8491001601bc038806b062206040cf800d00ce00cc2f8866b056501c6027800b087a003417f80691c9d01be0278041001e3a9c248800b00de12740c08311024101be027800d0022013c0348e5480d7013c029804100160c94038800d0242019e72380591c9d0196027807480670c9401987d2802b00fc0f34009802a002202dc7910011010e2d88008807f1694004403b897239ac05d805b1cce127465b400d803e0024230800900ce0074029800d08ae01bc021400d80ca0034029849d195a00ec01f406387e201e201fc49d195a058403384b5007e349c5d3817502da01aa01fc0cf00c617e47a0808f07b202d2006c00900a6003422b806f0106124403280751d4e10f401f8177018e0c440908e4a80df01bc00440838012115c0298067003a3054021406b811200ba033c01f009e01d400f8067012a002460c812880cf0024074801f08c210f4032ce530176397a029c45d0011013e2308008809300e4020c457001100e60058af8806b019c18440258b16019200bc017004a00d401c8055014a317201cce6f08ce36ba01ac05d00b202ba012c02500ba016465f4025999601547394017812e0f1402f80a8801f3054004c00519ca00e4012800b152a00d422d8049053a002405181bd0082003c00b84cf01761372007c00b006a003c07b8039004a14fa024c01d00d500e66728083001625344d48aef011600d40078b290012014c246808d009e00e40428017097e20d46878c430dca0ec419a863906ba0122042c009006a02340058053001e021422d80f6810b022c055404f801200d4046800b00a6022c0428017009e04bc055c8590f820ec41068b951949013e01a845b009d020e041880b006a116c0058009001e26a45948053009e04bc21c8017097e1e1c36f862d0c69020e405803508b602ec01a845b0106002c00480870ab610e429c83b1002e0bdc25f86ef13521a0402984de8097125c02540358156007401a811100d502ae0058b1280eb01d402d8069195901d603a8cae815336cc73f84671cf1029666284671995003e0028453001d028e00589a8809b105402640898112395a050c07b05d9025e667891f18c101860308dcd00b631a2030c06100d231aa04acd73025636fa044ce5d08ce36a2042c4bf1352014c57780b11299020e097803d001101d60308e5e80e3118c037c2e51da101ae0058a0e80230e640084069873e0042030c3a10021017e1d3801080bb0eac008405b8746004202cc3a5002101561d48010809f0e2c008404d88ca193a017c481005d0126241802e808f122c01740458b7200ba019c1b1036500c602c8b08805716d4018401984320042007c0450011002e023800b005e0034007801908a22b7c2148ce512fe00744ed80050012094c00b84bf0ee100660078018804b024c0044019801a007456b804f13b5003e0068025001600bc006801707660064015875b00de00cc2c3849908d21b243408b31000a002400e800f09b61e1c02489e8801f003c12d4033801a002c0178017003201bc1d9802b0eb600cc598801d0a72153c2eb804d001e1c644a5404d8766001400482f70dde1a041ec8d690f0e1f145e58049837a33944c4402b801a005c002800908aa0a8c352801100b604bc29c850310d90066005802f001a001400480190a72151c2a0812f002e0ecc17b86ef0d0225a4042401988b6007400685610a6200140048525002e12fc2e58451001600bc0088035008200642c185a9025e25a428186df1d9a18b45fe820d00563a1409f8eb700921b02015c56f085227cc68d899280330034002800900220d441ec8525001623fc0178017076601040158019118a394200cc00d00820014004801106a216cc1ec8525001623fc0178017076600ac72d8e510e0e1eb43e98019025d00ae00682b4804b0f642da802b004a15fc0378bfb106500ae2a081cb0a4a0f64005802b00de0134087805d00d500ae2a0852507b2002c2da86bf005601342d982f9014500ae2a0857f0b5221a4097841f00820ad40154025801602a40308b310049012625f804500aa10a4024896712c20a742d080fc809310a425f81bd00921b6c50e405593e629f44c981bd0091011602284550022135c02f800b03961a94151845100aa00bc00b8539025e0b1c281848708da2b5a02fc451162600d408882d0808b01140e580531352114405281c8808b005c0dd84550022016c02989a90a62258c050802f0526095412e820d0106011434c8aee80b7005c00884d7003a002c35282a308a200bc29c812f0a06339402a82c7090e10fa02ac6a50a9e21940384053837a0b42022c4bf07662ff41a88386802f005c5a2403d8a06004200bc01d0512005c0348948802f001401e8a91003a) (ReplayFast.packedGroup 4 0x14c15d402780a6233a011c053131500860298b0c803f014c51f401980a62c4200bc053006100560298a78801f014c007400d892e00ca004c007001a0a6c00a804f007a00240508053097a002c01b8ce51315002600480530091002600a804f007a001c006807b003e00240888006802b014c0058005000e239c0888030801b0034029800b147d003600381110016226a003c053001e014c003800b000a013c00b8bf90a5e021c34c807f12220034010847b064a0b3400a80910fb6050c00c40178016001400b80930045005e0298005009e00a4005832506fa11ec00b8e688033014c02080190542049c013402d808a011a014c0530069009e03080ef00d2026a00fc01f0051009600f802c8003007c000400d80860032010c1ff001900661d780a68023014c02780050042127400c8011129d0086008804f1d56029a008cce50021005e05d80691ccd005600a801700b2017c65c4017996e015473540159cce32cc02e8e68802300340058025064a005c01084b7096a013c0298005002a029c11c8ea703fe07f40138051002200ea013c00b064a009c034803b1c7237d472082350a35009e192873f0a3639a2012c00d004200fc027800b0622029c76b81f709fe13f40c88024802f013c25a84b70042005c0cf8026802f01f404080b9002d)) (q (ReplayFast.packedGroup 2 0x1c08888e68003002421c8011001e000401687e9001a0134015809c8003002400784390006004c0058007022223c443d80010035004e00580090022003c0038439002e009c00f801909220104049802f005200540098025062e008a004c0090062002c01040318016001c004811111d900be02980388053) (ReplayFast.packedGroup 0 0x3a0014000800b0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25420 : (runProg 6 (evenMask 217) (s25420,get4 s25420 0) p25420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h10 h32 h35 h64 h76 h79 h84 h91 h96 h99 h104 h108 h112 h116 h120
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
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
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s25420 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4559,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1017 84),Z5404,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u35 (R u7 Z1984 7) 35),Z6600,(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨Z3359,Z7568,Z3359,Z3359⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4789 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),Z5561,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2345,Z6808,Z2345,Z2345⟩,Z3613⟩,⟨⟨(R u65 Z431 65),Z4942,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,(R Z5767 u63 63),Z1487,Z1487⟩,⟨(R Z2665 u99 99),Z6950,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3837⟩,⟨⟨(R Z704 u74 74),(R Z5267 u63 63),(R Z704 u74 74),(R Z704 u74 74)⟩,⟨Z1761,Z6196,Z1761,Z1761⟩,⟨(R u121 Z2956 121),(R Z7263 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4271⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4630,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1051,(R Z5443 u91 91),Z1051,Z1051⟩,⟨(R (R Z2055 u48 48) u56 56),Z6717,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3425,(R Z7610 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z294,(R Z4820 u76 76),Z294,Z294⟩,⟨(R u57 Z1250 57),(R Z5661 u60 60),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2427 u63 63),Z6833,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3671⟩,⟨⟨(R Z515 u3 3),(R Z5001 u63 63),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1594,Z5807,Z1594,Z1594⟩,⟨Z2770,(R Z6990 u116 116),Z2770,Z2770⟩,(R Z3984 u76 76)⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z5303,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R u35 Z1825 35),Z6300,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u57 Z3034 57),Z7332,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4331 u91 91)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4695,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5473 u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u108 Z2164 108),Z6755,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3471,(R Z7707 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4858 u63 63) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1338 u74 74),Z5693,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u57 Z2518 57),(R Z6861 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3716⟩,⟨⟨Z602,(R Z5045 u60 60),Z602,Z602⟩,⟨(R u65 Z1692 65),(R Z5864 u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2853 120),(R Z7034 u116 116),(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z4059⟩,⟨⟨(R Z887 u20 20),Z5353,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1899,Z6404,Z1899,Z1899⟩,⟨(R u126 Z3199 126),Z7453,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4403⟩⟩,⟨⟨⟨Z159,(R Z4743 u76 76),Z159,Z159⟩,⟨(R u7 Z1132 7),Z5522,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u112 (R u108 Z2285 108) 112),(R Z6777 u116 116),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3551,(R Z7766 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4881 u60 60) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u32 Z1400 32),(R Z5724 u63 63),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6919,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3778⟩,⟨⟨Z652,(R (R Z5220 u60 60) u91 91),Z652,Z652⟩,⟨Z1740,Z6028,Z1740,Z1740⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z7222 u104 104),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,Z4211⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z5374,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1937,(R Z6488 u116 116),Z1937,Z1937⟩,⟨Z3317,Z7513,Z3317,Z3317⟩,Z4500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4574,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5410 u60 60),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1992 7),(R Z6656 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3376,Z7578,Z3376,Z3376⟩⟩,⟨⟨Z265,(R Z4794 u76 76),Z265,Z265⟩,⟨Z1182,(R Z5576 u63 63),Z1182,Z1182⟩,⟨(R u126 Z2382 126),(R Z6813 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3633⟩,⟨⟨(R u10 Z450 10),Z4948,(R u10 Z450 10),(R u10 Z450 10)⟩,⟨Z1498,(R Z5778 u63 63),Z1498,Z1498⟩,⟨Z2719,Z6961,Z2719,Z2719⟩,Z3854⟩,⟨⟨(R u7 Z714 7),(R Z5275 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u35 Z1771 35),Z6224,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨(R u121 Z2960 121),Z7282,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4282⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4636,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,(R Z5450 u91 91),Z1070,Z1070⟩,⟨(R u57 Z2095 57),Z6722,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3434,Z7634,Z3434,Z3434⟩⟩,⟨⟨Z298,(R Z4838 u76 76),Z298,Z298⟩,⟨(R u121 Z1271 121),Z5666,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2432 112),Z6839,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3679⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),Z5013,(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z5816 u60 60) u63 63),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u126 Z2806 126),(R Z6999 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R Z5312 u60 60) u63 63),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R Z6332 u104 104),Z1834,Z1834⟩,⟨(R u121 Z3055 121),(R Z7357 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z4704 u60 60),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1105,(R Z5484 u91 91),Z1105,Z1105⟩,⟨(R u35 Z2207 35),Z6761,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3495,Z7735,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z332 71),(R Z4863 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1347,Z5698,Z1347,Z1347⟩,⟨(R u121 Z2541 121),(R Z6872 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩,⟨⟨Z620,(R Z5052 u60 60),Z620,Z620⟩,⟨(R u65 Z1704 65),Z5964,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2857 120),Z7192,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4091⟩,⟨⟨(R u84 Z901 84),Z5358,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1905,Z6420,Z1905,Z1905⟩,⟨(R u126 Z3207 126),(R Z7466 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4416 u60 60)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R (R Z4750 u63 63) u76 76),(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨(R u7 Z1141 7),Z5527,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6788 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3569,(R Z7774 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z365 71),(R Z4894 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1447,(R Z5741 u60 60),Z1447,Z1447⟩,⟨Z2611,Z6924,Z2611,Z2611⟩,Z3793⟩,⟨⟨(R u10 Z663 10),(R Z5234 u63 63),(R u10 Z663 10),(R u10 Z663 10)⟩,⟨Z1746,Z6054,Z1746,Z1746⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z7232,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,Z4232⟩,⟨⟨(R u84 Z950 84),(R Z5380 u60 60),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1956,(R Z6516 u104 104),Z1956,Z1956⟩,⟨Z3322,Z7523,Z3322,Z3322⟩,(R Z4510 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4584 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1030,(R Z5419 u91 91),Z1030,Z1030⟩,⟨(R u7 Z1997 7),(R Z6680 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3384,(R Z7592 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z270,(R (R Z4801 u76 76) u91 91),Z270,Z270⟩,⟨(R u84 Z1220 84),(R Z5582 u60 60),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6818,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3644⟩,⟨⟨(R u10 Z456 10),(R Z4956 u91 91),(R u10 Z456 10),(R u10 Z456 10)⟩,⟨(R u126 Z1536 126),(R Z5785 u63 63),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6973,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3875⟩,⟨⟨(R u7 Z722 7),Z5280,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u35 (R Z1788 u3 3) 35),Z6248,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨(R u121 Z2964 121),Z7296,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4298⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4648 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,(R Z5455 u91 91),Z1075,Z1075⟩,⟨(R u121 Z2121 121),(R Z6729 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3449,Z7651,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z309 7),(R Z4843 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1288,(R Z5671 u63 63),Z1288,Z1288⟩,⟨(R Z2453 u79 79),Z6847,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3692⟩,⟨⟨Z551,(R Z5019 u60 60),Z551,Z551⟩,⟨(R u32 Z1614 32),(R Z5831 u63 63),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7007 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4014 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5323 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z6362,Z1871,Z1871⟩,⟨(R u108 Z3107 108),(R Z7375 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R (R Z4368 u63 63) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4715 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1119,(R (R Z5498 u63 63) u91 91),Z1119,Z1119⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6765,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3505,Z7742,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z336 7),(R Z4868 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1362,Z5708,Z1362,Z1362⟩,⟨(R u121 Z2550 121),Z6901,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3750⟩,⟨⟨Z632,Z5197,Z632,Z632⟩,⟨Z1724,Z5984,Z1724,Z1724⟩,⟨Z2862,Z7203,Z2862,Z2862⟩,(R Z4115 u60 60)⟩,⟨⟨(R u84 Z905 84),Z5363,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1920,Z6448,Z1920,Z1920⟩,⟨Z3254,Z7491,Z3254,Z3254⟩,Z4474⟩⟩,⟨⟨⟨Z194,(R Z4774 u76 76),Z194,Z194⟩,⟨(R u7 Z1148 7),Z5534,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2321 u61 61),Z6794,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3575,(R Z7806 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z387,(R (R Z4900 u63 63) u76 76),Z387,Z387⟩,⟨(R (R Z1470 u30 30) u61 61),Z5755,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2620,Z6935,Z2620,Z2620⟩,Z3806⟩,⟨⟨Z686,Z5252,Z686,Z686⟩,⟨Z1753,(R Z6084 u104 104),Z1753,Z1753⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7251,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4246 u60 60)⟩,⟨⟨(R u84 Z999 84),Z5386,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1969,(R Z6552 u104 104),Z1969,Z1969⟩,⟨Z3331,Z7530,Z3331,Z3331⟩,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4604,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,(R Z5426 u91 91),Z1044,Z1044⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6712 u116 116),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3412,Z7597,Z3412,Z3412⟩⟩,⟨⟨Z286,(R (R (R Z4811 u60 60) u76 76) u91 91),Z286,Z286⟩,⟨Z1235,Z5655,Z1235,Z1235⟩,⟨Z2401,Z6823,Z2401,Z2401⟩,Z3651⟩,⟨⟨Z496,Z4991,Z496,Z496⟩,⟨(R Z1547 u96 96),(R Z5795 u63 63),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2761,(R Z6980 u116 116),Z2761,Z2761⟩,(R Z3967 u60 60)⟩,⟨⟨(R u32 Z764 32),(R Z5290 u60 60),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u35 Z1819 35),(R Z6276 u104 104),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7302 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4307 u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4687 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R Z5465 u91 91),Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z6751,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3456,(R Z7662 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4848 u63 63) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1319,Z5681,Z1319,Z1319⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),(R Z6854 u116 116),(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,Z3710⟩,⟨⟨(R u10 Z558 10),(R Z5027 u60 60),(R u10 Z558 10),(R u10 Z558 10)⟩,⟨Z1659,(R Z5855 u60 60),Z1659,Z1659⟩,⟨Z2825,(R Z7022 u104 104),Z2825,Z2825⟩,(R (R Z4042 u60 60) u76 76)⟩,⟨⟨Z859,Z5332,Z859,Z859⟩,⟨Z1893,(R Z6384 u104 104),Z1893,Z1893⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7421 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4384⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4732 u60 60) u63 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1126,(R (R Z5504 u60 60) u91 91),Z1126,Z1126⟩,⟨(R u108 Z2276 108),Z6771,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3531,(R Z7757 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4874 u60 60) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1366,(R Z5716 u63 63),Z1366,Z1366⟩,⟨Z2576,Z6906,Z2576,Z2576⟩,Z3756⟩,⟨⟨(R Z647 u79 79),(R Z5206 u60 60),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1734,Z6008,Z1734,Z1734⟩,⟨Z2866,(R Z7213 u116 116),Z2866,Z2866⟩,(R Z4196 u91 91)⟩,⟨⟨Z915,Z5369,Z915,Z915⟩,⟨Z1924,Z6464,Z1924,Z1924⟩,⟨(R Z3258 u128 128),Z7504,(R Z3258 u128 128),(R Z3258 u128 128)⟩,Z4492⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4782 u60 60) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5550 u63 63),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2336,Z6803,Z2336,Z2336⟩,⟨Z3593,(R (R Z7835 u104 104) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z424 65),Z4933,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1475,(R Z5760 u63 63),Z1475,Z1475⟩,⟨(R Z2661 u116 116),Z6940,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3824⟩,⟨⟨(R Z700 u74 74),Z5259,(R Z700 u74 74),(R Z700 u74 74)⟩,⟨Z1757,Z6176,Z1757,Z1757⟩,⟨(R u121 Z2952 121),Z7257,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4254 u91 91)⟩,⟨⟨(R u84 Z1007 84),Z5392,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1974 u104 104),Z6580,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3352,(R Z7544 u116 116),Z3352,Z3352⟩,(R Z4546 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4567,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5406 u60 60),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1986 7),(R Z6612 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3372,Z7569,Z3372,Z3372⟩⟩,⟨⟨Z247,(R Z4790 u76 76),Z247,Z247⟩,⟨(R u71 Z1172 71),(R Z5564 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2346,Z6809,Z2346,Z2346⟩,Z3619⟩,⟨⟨(R Z436 u74 74),Z4944,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1495,Z5774,Z1495,Z1495⟩,⟨Z2669,Z6951,Z2669,Z2669⟩,Z3839⟩,⟨⟨(R u7 Z707 7),Z5268,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1762,Z6200,Z1762,Z1762⟩,⟨(R u121 Z2957 121),(R Z7267 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4272⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4631,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1053,(R Z5444 u91 91),Z1053,Z1053⟩,⟨Z2083,Z6718,Z2083,Z2083⟩,⟨Z3427,(R Z7621 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z295,(R Z4822 u76 76),Z295,Z295⟩,⟨(R u57 Z1254 57),(R Z5662 u63 63),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2428 112),(R Z6834 u104 104),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3674⟩,⟨⟨(R Z519 u3 3),Z5008,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5810 u63 63),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2771,Z6992,Z2771,Z2771⟩,(R Z3988 u76 76)⟩,⟨⟨Z811,(R Z5305 u60 60),Z811,Z811⟩,⟨(R u35 Z1828 35),Z6304,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u121 Z3045 121),Z7335,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4696,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5476 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 Z2173 108),Z6756,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3472,(R Z7710 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z326 71),(R Z4859 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1339 u74 74),Z5694,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u57 Z2522 57),Z6862,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3718⟩,⟨⟨Z609,(R Z5046 u63 63),Z609,Z609⟩,⟨(R u65 Z1694 65),(R (R Z5868 u60 60) u63 63),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2854 120),Z7179,(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z4060⟩,⟨⟨(R u84 Z892 84),Z5354,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1900,Z6410,Z1900,Z1900⟩,⟨(R u126 Z3204 126),(R Z7456 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4404⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R Z4745 u76 76),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u7 Z1135 7),Z5523,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6780,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3563,Z7767,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4882 u63 63) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u32 Z1406 32),Z5727,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2596,Z6920,Z2596,Z2596⟩,Z3780⟩,⟨⟨(R u10 Z653 10),(R (R Z5221 u63 63) u91 91),(R u10 Z653 10),(R u10 Z653 10)⟩,⟨Z1741,Z6036,Z1741,Z1741⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7225 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z4215⟩,⟨⟨(R Z943 u3 3),Z5376,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6492,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3318,Z7516,Z3318,Z3318⟩,(R Z4506 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4575,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5413 u60 60),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1993 7),Z6664,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3378,Z7588,Z3378,Z3378⟩⟩,⟨⟨Z267,(R Z4795 u76 76),Z267,Z267⟩,⟨(R (R Z1205 u20 20) u56 56),Z5577,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u126 Z2384 126),Z6815,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3635⟩,⟨⟨(R u10 Z452 10),(R Z4950 u60 60),(R u10 Z452 10),(R u10 Z452 10)⟩,⟨Z1499,(R Z5781 u60 60),Z1499,Z1499⟩,⟨Z2735,Z6962,Z2735,Z2735⟩,Z3861⟩,⟨⟨(R u7 Z716 7),(R Z5276 u63 63),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u35 Z1773 35),Z6232,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u121 Z2961 121),(R (R Z7285 u104 104) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4283⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4642 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1072,(R (R Z5452 u60 60) u91 91),Z1072,Z1072⟩,⟨(R u121 Z2115 121),Z6725,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3441,Z7637,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z302 7),(R Z4839 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1279 121),Z5667,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2433 112),Z6842,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3689⟩,⟨⟨(R u10 Z547 10),Z5015,(R u10 Z547 10),(R u10 Z547 10)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5826 u60 60),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u126 Z2807 126),Z7000,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4004 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5315 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1837,Z6340,Z1837,Z1837⟩,⟨(R u121 Z3056 121),(R Z7360 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4707 u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R (R Z5486 u60 60) u91 91),Z1108,Z1108⟩,⟨(R Z2212 u44 44),(R Z6762 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3498,(R Z7736 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4864 u76 76),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1349,(R Z5700 u60 60),Z1349,Z1349⟩,⟨(R u121 Z2542 121),(R Z6875 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3738⟩,⟨⟨Z621,(R Z5053 u63 63),Z621,Z621⟩,⟨(R Z1706 u99 99),Z5968,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u120 Z2858 120),Z7193,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4102⟩,⟨⟨(R u84 Z902 84),Z5359,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1911,Z6428,Z1911,Z1911⟩,⟨(R u126 Z3208 126),(R Z7477 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4420 u63 63)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4769 u76 76) u91 91),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1143 7),Z5528,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6791 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3570,(R (R Z7789 u104 104) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4896 u60 60) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,(R Z5745 u60 60),Z1461,Z1461⟩,⟨(R Z2612 u116 116),Z6926,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3800⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5247,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1750,Z6056,Z1750,Z1750⟩,⟨(R u57 Z2941 57),(R Z7236 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4235⟩,⟨⟨(R Z969 u91 91),(R Z5381 u63 63),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1957,Z6524,Z1957,Z1957⟩,⟨Z3325,Z7525,Z3325,Z3325⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4587 u63 63),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,(R Z5420 u91 91),Z1032,Z1032⟩,⟨(R u71 Z2018 71),(R (R Z6684 u104 104) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3385,Z7594,Z3385,Z3385⟩⟩,⟨⟨Z271,(R (R Z4805 u76 76) u91 91),Z271,Z271⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5583 u63 63),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u126 Z2391 126),Z6819,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3645⟩,⟨⟨(R u10 Z459 10),(R Z4962 u91 91),(R u10 Z459 10),(R u10 Z459 10)⟩,⟨(R u126 Z1544 126),(R (R Z5788 u60 60) u63 63),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6974,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3881⟩,⟨⟨(R u7 Z723 7),(R Z5283 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u35 (R Z1790 u3 3) 35),Z6256,(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7297,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4299⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4675,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R (R Z5462 u60 60) u91 91),Z1076,Z1076⟩,⟨(R u121 Z2123 121),Z6730,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3451,Z7652,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z310 7),(R Z4844 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u10 Z1302 10),Z5672,(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨(R u112 (R u108 Z2481 108) 112),Z6848,(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,Z3694⟩,⟨⟨Z552,(R Z5020 u63 63),Z552,Z552⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5833 u60 60),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u126 Z2815 126),Z7010,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4027 u76 76)⟩,⟨⟨(R u65 Z851 65),(R (R Z5325 u60 60) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z6368,Z1879,Z1879⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7390 u104 104) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,Z4376⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4716 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1123,(R Z5499 u91 91),Z1123,Z1123⟩,⟨(R u108 Z2271 108),Z6766,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3519,(R Z7743 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z337 7),(R Z4870 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1363,Z5709,Z1363,Z1363⟩,⟨(R u121 Z2551 121),Z6902,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3752⟩,⟨⟨Z635,Z5198,Z635,Z635⟩,⟨Z1726,Z5990,Z1726,Z1726⟩,⟨Z2863,Z7204,Z2863,Z2863⟩,(R Z4116 u60 60)⟩,⟨⟨(R u84 Z906 84),Z5364,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1921,Z6452,Z1921,Z1921⟩,⟨Z3255,Z7492,Z3255,Z3255⟩,Z4476⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4775 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5540 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2330,Z6795,Z2330,Z2330⟩,⟨Z3579,(R Z7809 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R (R (R Z4903 u60 60) u63 63) u76 76),(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5756,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u35 Z2623 35),Z6936,(R u35 Z2623 35),(R u35 Z2623 35)⟩,Z3808⟩,⟨⟨Z692,(R Z5256 u60 60),Z692,Z692⟩,⟨Z1754,Z6092,Z1754,Z1754⟩,⟨(R u121 Z2949 121),(R Z7252 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4247 u60 60)⟩,⟨⟨(R u84 Z1001 84),(R Z5388 u60 60),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1971 u104 104),Z6560,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3339,Z7531,Z3339,Z3339⟩,Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4614 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R Z5427 u91 91),Z1046,Z1046⟩,⟨(R Z2052 u48 48),Z6714,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3413,Z7599,Z3413,Z3413⟩⟩,⟨⟨Z288,(R (R (R Z4812 u63 63) u76 76) u91 91),Z288,Z288⟩,⟨(R u57 Z1239 57),Z5657,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2423 u48 48),Z6826,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3663⟩,⟨⟨Z499,Z4992,Z499,Z499⟩,⟨Z1553,Z5802,Z1553,Z1553⟩,⟨Z2766,Z6981,Z2766,Z2766⟩,(R Z3975 u76 76)⟩,⟨⟨(R u32 Z770 32),(R Z5291 u63 63),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u35 Z1821 35),Z6284,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z3018,Z7308,Z3018,Z3018⟩,(R Z4308 u60 60)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4688 u60 60),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1088,(R Z5469 u91 91),Z1088,Z1088⟩,⟨Z2131,Z6752,Z2131,Z2131⟩,⟨Z3458,(R Z7673 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z319 71),(R Z4850 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1325,Z5682,Z1325,Z1325⟩,⟨Z2507,Z6857,Z2507,Z2507⟩,Z3712⟩,⟨⟨(R u10 Z560 10),(R Z5028 u63 63),(R u10 Z560 10),(R u10 Z560 10)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5856 u63 63),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R Z2848 u56 56),(R Z7025 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4043 u60 60) u76 76)⟩,⟨⟨Z864,(R Z5338 u60 60),Z864,Z864⟩,⟨Z1894,Z6392,Z1894,Z1894⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7428,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4392⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4734 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1127,(R (R Z5505 u63 63) u91 91),Z1127,Z1127⟩,⟨(R u112 (R u108 Z2279 108) 112),Z6773,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3533,Z7758,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z341 7),(R Z4877 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1394,Z5717,Z1394,Z1394⟩,⟨(R (R Z2581 u54 54) u58 58),Z6908,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3757⟩,⟨⟨(R Z649 u79 79),(R Z5207 u63 63),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1735,(R Z6012 u104 104),Z1735,Z1735⟩,⟨Z2868,Z7217,Z2868,Z2868⟩,Z4199⟩,⟨⟨Z932,(R Z5371 u60 60),Z932,Z932⟩,⟨Z1925,Z6472,Z1925,Z1925⟩,⟨(R Z3259 u128 128),Z7506,(R Z3259 u128 128),(R Z3259 u128 128)⟩,Z4496⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4783 u63 63) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z5554,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2339,(R Z6804 u116 116),Z2339,Z2339⟩,⟨Z3594,(R Z7840 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z427 65),(R Z4935 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1476,Z5762,Z1476,Z1476⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6941 u104 104),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3830⟩,⟨⟨(R Z701 u74 74),Z5262,(R Z701 u74 74),(R Z701 u74 74)⟩,⟨Z1758,Z6184,Z1758,Z1758⟩,⟨(R u121 Z2953 121),Z7259,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4266⟩,⟨⟨(R u84 Z1008 84),Z5393,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1976 u104 104),(R Z6584 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3353,Z7545,Z3353,Z3353⟩,(R Z4547 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4570,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5407 u63 63),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1987 7),Z6620,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3373,Z7572,Z3373,Z3373⟩⟩,⟨⟨Z262,(R Z4791 u76 76),Z262,Z262⟩,⟨(R u71 Z1174 71),(R Z5565 u63 63),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6810,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3620⟩,⟨⟨(R u10 Z441 10),Z4946,(R u10 Z441 10),(R u10 Z441 10)⟩,⟨Z1496,Z5775,Z1496,Z1496⟩,⟨(R (R Z2687 u56 56) u60 60),Z6953,(R (R Z2687 u56 56) u60 60),(R (R Z2687 u56 56) u60 60)⟩,Z3840⟩,⟨⟨(R u7 Z710 7),Z5269,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1763,Z6212,Z1763,Z1763⟩,⟨(R u121 Z2958 121),(R Z7270 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4275⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1054,(R Z5446 u91 91),Z1054,Z1054⟩,⟨(R u57 Z2086 57),Z6719,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3428,Z7622,Z3428,Z3428⟩⟩,⟨⟨Z296,(R (R Z4824 u60 60) u76 76),Z296,Z296⟩,⟨(R u121 Z1268 121),Z5663,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2429 112),(R Z6837 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3675⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z5010 u60 60),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5812 u60 60),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6995,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,(R (R Z3990 u76 76) u91 91)⟩,⟨⟨(R u1 Z814 1),(R Z5308 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1830,Z6316,Z1830,Z1830⟩,⟨(R u121 Z3046 121),Z7337,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4702 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1103,(R (R Z5480 u63 63) u91 91),Z1103,Z1103⟩,⟨(R Z2187 u74 74),Z6758,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3488,(R (R Z7725 u104 104) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z328 71),(R Z4860 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1340 u74 74),(R Z5696 u60 60),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u121 Z2535 121),(R Z6869 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733⟩,⟨⟨Z615,Z5047,Z615,Z615⟩,⟨(R u65 Z1695 65),(R (R Z5871 u60 60) u63 63),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2855 120),Z7185,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4083⟩,⟨⟨(R u84 Z894 84),Z5355,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1902,Z6412,Z1902,Z1902⟩,⟨(R u126 Z3205 126),(R Z7459 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4408⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4746 u76 76),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u7 Z1137 7),Z5524,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2295,Z6783,Z2295,Z2295⟩,⟨Z3566,(R Z7768 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4892 u60 60) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1435 84),(R Z5730 u60 60),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2607 u116 116),Z6922,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3782⟩,⟨⟨Z654,Z5223,Z654,Z654⟩,⟨Z1743,Z6040,Z1743,Z1743⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z7227,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,Z4222⟩,⟨⟨(R u84 Z944 84),Z5377,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6500,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3319,(R Z7520 u116 116),Z3319,Z3319⟩,(R Z4507 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4582 u60 60),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R Z5414 u63 63),Z1023,Z1023⟩,⟨(R u35 (R u7 Z1995 7) 35),(R Z6668 u116 116),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨Z3380,Z7589,Z3380,Z3380⟩⟩,⟨⟨Z268,(R (R Z4797 u60 60) u76 76),Z268,Z268⟩,⟨(R u120 Z1212 120),(R Z5579 u60 60),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6816 u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3641⟩,⟨⟨(R u10 Z453 10),(R Z4951 u63 63),(R u10 Z453 10),(R u10 Z453 10)⟩,⟨(R u126 Z1533 126),(R Z5782 u63 63),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6965,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3866⟩,⟨⟨(R u7 Z719 7),Z5277,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u35 Z1779 35),Z6236,(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨(R u121 Z2962 121),(R Z7290 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4643 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1073,(R (R Z5453 u63 63) u91 91),Z1073,Z1073⟩,⟨(R u121 Z2117 121),(R Z6726 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3443,(R Z7641 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z304 7),(R Z4840 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),Z5668,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2435 112),(R Z6843 u104 104),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3690⟩,⟨⟨(R u10 Z548 10),Z5016,(R u10 Z548 10),(R u10 Z548 10)⟩,⟨(R u32 Z1611 32),Z5828,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7001,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4011 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5317 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1859 108),Z6350,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z3058 121),Z7367,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4362 u60 60) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4708 u63 63),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R (R Z5487 u63 63) u91 91),Z1114,Z1114⟩,⟨(R u108 Z2222 108),Z6763,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3501,Z7738,Z3501,Z3501⟩⟩,⟨⟨Z334,(R (R Z4866 u60 60) u76 76),Z334,Z334⟩,⟨Z1351,(R Z5703 u60 60),Z1351,Z1351⟩,⟨(R u121 Z2544 121),(R (R Z6876 u104 104) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3739⟩,⟨⟨Z625,(R (R Z5056 u60 60) u63 63),Z625,Z625⟩,⟨Z1712,Z5972,Z1712,Z1712⟩,⟨(R u120 Z2859 120),Z7196,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z4103⟩,⟨⟨(R u84 Z903 84),(R Z5361 u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1914,(R Z6432 u104 104),Z1914,Z1914⟩,⟨(R u126 Z3209 126),(R (R Z7481 u104 104) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4470⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4772 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1145 7),(R Z5530 u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6792,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3572,Z7795,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4897 u63 63) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1464,(R Z5748 u60 60),Z1464,Z1464⟩,⟨Z2613,Z6929,Z2613,Z2613⟩,Z3801⟩,⟨⟨Z680,Z5248,Z680,Z680⟩,⟨Z1751,Z6068,Z1751,Z1751⟩,⟨(R u57 Z2945 57),Z7248,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4236⟩,⟨⟨(R u84 Z997 84),Z5382,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1959,Z6536,Z1959,Z1959⟩,⟨Z3326,(R Z7526 u104 104),Z3326,Z3326⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4602,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1038,(R Z5422 u91 91),Z1038,Z1038⟩,⟨(R u71 Z2019 71),(R Z6688 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3386,(R Z7595 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z272,(R (R Z4808 u76 76) u91 91),Z272,Z272⟩,⟨(R u120 Z1224 120),(R (R Z5586 u60 60) u63 63),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u126 Z2393 126),Z6820,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3647⟩,⟨⟨(R u10 Z461 10),(R (R Z4964 u60 60) u91 91),(R u10 Z461 10),(R u10 Z461 10)⟩,⟨(R u126 Z1545 126),Z5791,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2757,Z6976,Z2757,Z2757⟩,(R Z3895 u76 76)⟩,⟨⟨(R u7 Z725 7),Z5287,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u35 (R Z1791 u3 3) 35),Z6260,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7298,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4300⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4678,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R (R Z5463 u63 63) u91 91),Z1077,Z1077⟩,⟨(R u121 Z2125 121),Z6749,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3454,Z7654,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z316 7),(R Z4845 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5674,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6850,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,Z3696⟩,⟨⟨Z554,Z5021,Z554,Z554⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5834 u63 63),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u126 Z2816 126),(R Z7011 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z5326 u63 63) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,Z6370,Z1885,Z1885⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7401,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4730 u60 60) u63 63),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1124,(R (R Z5501 u60 60) u91 91),Z1124,Z1124⟩,⟨(R u112 (R u108 Z2273 108) 112),Z6767,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3524,(R Z7746 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z338 7),(R Z4871 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1364,Z5713,Z1364,Z1364⟩,⟨Z2556,Z6903,Z2556,Z2556⟩,Z3753⟩,⟨⟨Z644,Z5200,Z644,Z644⟩,⟨Z1729,Z5992,Z1729,Z1729⟩,⟨Z2864,Z7205,Z2864,Z2864⟩,(R Z4119 u63 63)⟩,⟨⟨Z908,Z5365,Z908,Z908⟩,⟨Z1922,Z6456,Z1922,Z1922⟩,⟨Z3256,Z7502,Z3256,Z3256⟩,Z4490⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4779 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5541 u63 63),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2332,Z6796,Z2332,Z2332⟩,⟨Z3589,(R (R Z7810 u104 104) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z4926,(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5757,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u35 Z2632 35),Z6937,(R u35 Z2632 35),(R u35 Z2632 35)⟩,Z3809⟩,⟨⟨Z693,(R Z5257 u63 63),Z693,Z693⟩,⟨Z1755,Z6100,Z1755,Z1755⟩,⟨(R u121 Z2950 121),(R Z7255 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4248 u60 60)⟩,⟨⟨(R u84 Z1002 84),(R Z5389 u63 63),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1972 u104 104),(R Z6562 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3341,(R Z7541 u104 104),Z3341,Z3341⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4615 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1047,(R (R Z5429 u60 60) u91 91),Z1047,Z1047⟩,⟨(R Z2053 u56 56),Z6715,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3422,Z7602,Z3422,Z3422⟩⟩,⟨⟨Z289,(R Z4816 u76 76),Z289,Z289⟩,⟨(R u57 Z1242 57),Z5658,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z6827 u116 116),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3665⟩,⟨⟨Z503,Z4996,Z503,Z503⟩,⟨(R u32 Z1554 32),(R Z5805 u60 60),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2767,Z6983,Z2767,Z2767⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z780 u48 48),Z5298,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u35 Z1822 35),Z6292,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u57 Z3032 57),Z7322,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4310 u63 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4691 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5471 u60 60) u91 91),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u10 Z2145 10),Z6753,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3469,(R Z7676 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z321 71),(R Z4854 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1336,Z5683,Z1336,Z1336⟩,⟨(R u57 Z2509 57),(R Z6858 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713⟩,⟨⟨(R Z571 u44 44),(R Z5034 u60 60),(R Z571 u44 44),(R Z571 u44 44)⟩,⟨(R u1 Z1666 1),(R Z5858 u60 60),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7026,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R (R Z4044 u60 60) u76 76)⟩,⟨⟨Z882,(R Z5339 u63 63),Z882,Z882⟩,⟨Z1897,(R Z6394 u116 116),Z1897,Z1897⟩,⟨(R u126 Z3197 126),Z7444,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4399⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4739 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1128,(R (R (R Z5508 u60 60) u63 63) u91 91),Z1128,Z1128⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z6774 u104 104),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3534,(R Z7760 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z342 7),(R Z4878 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 Z1395 32),Z5720,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6911,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3763⟩,⟨⟨Z650,(R Z5212 u91 91),Z650,Z650⟩,⟨Z1736,Z6020,Z1736,Z1736⟩,⟨Z2877,Z7218,Z2877,Z2877⟩,Z4200⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z5372 u63 63),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1928,(R Z6476 u104 104),Z1928,Z1928⟩,⟨(R Z3260 u128 128),(R Z7510 u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩,Z4498⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4787 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5557 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2342,Z6805,Z2342,Z2342⟩,⟨Z3595,(R Z7842 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z428 65),(R Z4936 u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1484,Z5764,Z1484,Z1484⟩,⟨(R (R Z2663 u99 99) u116 116),Z6947,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3833⟩,⟨⟨Z702,Z5263,Z702,Z702⟩,⟨Z1759,Z6188,Z1759,Z1759⟩,⟨(R u121 Z2954 121),(R Z7260 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4267⟩,⟨⟨(R u84 Z1010 84),(R Z5395 u60 60),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1977,Z6592,Z1977,Z1977⟩,⟨Z3355,(R (R Z7559 u104 104) u116 116),Z3355,Z3355⟩,(R Z4548 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4571,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5408,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u35 (R u7 Z1990 7) 35),Z6628,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨Z3375,Z7577,Z3375,Z3375⟩⟩,⟨⟨Z263,(R Z4793 u76 76),Z263,Z263⟩,⟨(R u71 Z1175 71),(R Z5575 u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2380 126),Z6812,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3632⟩,⟨⟨(R u10 Z444 10),Z4947,(R u10 Z444 10),(R u10 Z444 10)⟩,⟨Z1497,(R Z5777 u60 60),Z1497,Z1497⟩,⟨(R (R (R Z2692 u20 20) u56 56) u60 60),(R Z6957 u116 116),(R (R (R Z2692 u20 20) u56 56) u60 60),(R (R (R Z2692 u20 20) u56 56) u60 60)⟩,Z3841⟩,⟨⟨(R u7 Z713 7),Z5273,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1764,(R Z6216 u104 104),Z1764,Z1764⟩,⟨(R u121 Z2959 121),(R Z7281 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4276⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4634,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1058,(R Z5448 u91 91),Z1058,Z1058⟩,⟨(R u57 Z2089 57),Z6720,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3430,(R (R Z7625 u104 104) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z297,(R (R Z4825 u63 63) u76 76),Z297,Z297⟩,⟨(R u121 Z1270 121),Z5664,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2430 112),Z6838,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3677⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5011 u63 63),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5813 u63 63),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u126 Z2803 126),(R Z6996 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z3995 u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5309 u63 63),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,Z6328,Z1831,Z1831⟩,⟨(R u121 Z3047 121),Z7353,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4703 u60 60),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1104,(R Z5483 u91 91),Z1104,Z1104⟩,⟨Z2189,(R Z6759 u104 104),Z2189,Z2189⟩,⟨Z3491,Z7733,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z329 71),(R Z4862 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1346,(R Z5697 u63 63),Z1346,Z1346⟩,⟨(R u121 Z2538 121),Z6871,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3735⟩,⟨⟨Z618,(R Z5049 u60 60),Z618,Z618⟩,⟨(R u65 Z1703 65),Z5956,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2856 120),(R Z7186 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z4084⟩,⟨⟨Z897,Z5357,Z897,Z897⟩,⟨Z1903,Z6416,Z1903,Z1903⟩,⟨(R u126 Z3206 126),(R Z7463 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4415 u60 60)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z4749 u60 60) u76 76),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u7 Z1139 7),Z5526,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2310,Z6787,Z2310,Z2310⟩,⟨Z3568,(R Z7771 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4893 u63 63) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z5731 u63 63),(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R Z2608 u116 116),Z6923,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3783⟩,⟨⟨(R u10 Z657 10),(R Z5233 u60 60),(R u10 Z657 10),(R u10 Z657 10)⟩,⟨Z1744,Z6052,Z1744,Z1744⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z7229,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,Z4224⟩,⟨⟨(R u84 Z947 84),Z5378,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6512,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3321,Z7522,Z3321,Z3321⟩,(R Z4508 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4583 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1025,(R (R Z5417 u60 60) u63 63),Z1025,Z1025⟩,⟨(R u35 (R u7 Z1996 7) 35),Z6672,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨Z3382,Z7591,Z3382,Z3382⟩⟩,⟨⟨Z269,(R (R Z4798 u63 63) u76 76),Z269,Z269⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5580 u63 63),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6817,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3642⟩,⟨⟨(R u10 Z455 10),(R Z4955 u91 91),(R u10 Z455 10),(R u10 Z455 10)⟩,⟨(R u126 Z1535 126),(R Z5784 u60 60),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6972,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3868⟩,⟨⟨(R u7 Z720 7),Z5279,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u35 (R Z1787 u3 3) 35),Z6244,(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨(R u121 Z2963 121),Z7295,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4644 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1074,(R Z5454 u91 91),Z1074,Z1074⟩,⟨(R u121 Z2119 121),Z6728,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3446,Z7646,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z308 7),(R Z4841 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1282 u91 91),(R Z5670 u60 60),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2441,(R Z6846 u116 116),Z2441,Z2441⟩,Z3691⟩,⟨⟨(R u10 Z549 10),Z5017,(R u10 Z549 10),(R u10 Z549 10)⟩,⟨(R u32 Z1612 32),(R Z5830 u60 60),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7003,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z4012 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5319 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6352,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R Z3069 u91 91),(R Z7372 u104 104),(R Z3069 u91 91),(R Z3069 u91 91)⟩,(R (R Z4364 u60 60) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4714 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,(R (R Z5497 u60 60) u91 91),Z1118,Z1118⟩,⟨(R Z2241 u99 99),Z6764,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3503,(R Z7739 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4867 u63 63) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R (R Z5707 u60 60) u63 63),Z1358,Z1358⟩,⟨(R u121 Z2548 121),(R Z6881 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3741⟩,⟨⟨Z631,(R Z5193 u91 91),Z631,Z631⟩,⟨Z1723,Z5980,Z1723,Z1723⟩,⟨(R u120 Z2860 120),(R Z7200 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z4104⟩,⟨⟨(R u84 Z904 84),(R Z5362 u63 63),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1919,Z6440,Z1919,Z1919⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7486 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,Z4472⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4773 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1146 7),(R Z5531 u63 63),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6793,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3574,(R Z7803 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4899 u60 60) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5752 u60 60) u63 63),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u35 Z2619 35),Z6931,(R u35 Z2619 35),(R u35 Z2619 35)⟩,Z3805⟩,⟨⟨Z681,Z5250,Z681,Z681⟩,⟨Z1752,Z6080,Z1752,Z1752⟩,⟨(R u57 Z2947 57),Z7249,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4239⟩,⟨⟨(R u84 Z998 84),Z5385,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1960,Z6548,Z1960,Z1960⟩,⟨Z3327,Z7528,Z3327,Z3327⟩,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4603,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1041,(R Z5423 u91 91),Z1041,Z1041⟩,⟨(R u71 Z2023 71),Z6708,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3388,Z7596,Z3388,Z3388⟩⟩,⟨⟨Z284,(R (R Z4809 u76 76) u91 91),Z284,Z284⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5653,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u126 Z2394 126),Z6821,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3649⟩,⟨⟨(R u10 Z462 10),(R Z4977 u60 60),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u126 Z1546 126),(R Z5794 u60 60),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2758,(R Z6977 u104 104),Z2758,Z2758⟩,Z3955⟩,⟨⟨Z758,Z5288,Z758,Z758⟩,⟨Z1818,Z6272,Z1818,Z1818⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7299,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4306 u60 60)⟩⟩,⟨⟨⟨Z35,Z4679,Z35,Z35⟩,⟨Z1079,(R Z5464 u91 91),Z1079,Z1079⟩,⟨(R u121 Z2126 121),Z6750,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3455,Z7661,Z3455,Z3455⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4847 u60 60) u76 76),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1316,(R Z5678 u60 60),Z1316,Z1316⟩,⟨(R u112 (R u108 Z2493 108) 112),(R Z6851 u104 104),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,Z3707⟩,⟨⟨(R u10 Z557 10),Z5024,(R u10 Z557 10),(R u10 Z557 10)⟩,⟨(R u32 (R Z1627 u30 30) 32),(R (R Z5837 u60 60) u63 63),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R u126 Z2818 126),(R Z7014 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4032 u76 76)⟩,⟨⟨(R u65 Z856 65),Z5328,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,Z6380,Z1888,Z1888⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7413,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4383⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4731 u60 60) u63 63),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,(R (R Z5502 u63 63) u91 91),Z1125,Z1125⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6768,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3527,(R Z7754 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z339 7),(R Z4872 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1365,(R Z5715 u60 60),Z1365,Z1365⟩,⟨Z2560,Z6905,Z2560,Z2560⟩,Z3754⟩,⟨⟨(R Z646 u79 79),Z5204,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1730,Z5996,Z1730,Z1730⟩,⟨Z2865,Z7207,Z2865,Z2865⟩,Z4191⟩,⟨⟨Z909,Z5367,Z909,Z909⟩,⟨Z1923,Z6460,Z1923,Z1923⟩,⟨Z3257,Z7503,Z3257,Z3257⟩,Z4491⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4780 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5549 u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2334,Z6800,Z2334,Z2334⟩,⟨Z3591,(R Z7815 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z398 1),Z4927,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1474,(R Z5759 u60 60),Z1474,Z1474⟩,⟨(R (R Z2660 u99 99) u116 116),Z6938,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3823⟩,⟨⟨(R Z699 u74 74),Z5258,(R Z699 u74 74),(R Z699 u74 74)⟩,⟨Z1756,Z6172,Z1756,Z1756⟩,⟨(R u121 Z2951 121),Z7256,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4251 u63 63)⟩,⟨⟨(R u84 Z1004 84),Z5391,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1973 u104 104),Z6572,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3351,Z7543,Z3351,Z3351⟩,Z4539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4616 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,(R (R Z5430 u63 63) u91 91),Z1049,Z1049⟩,⟨(R (R Z2054 u48 48) u56 56),Z6716,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3424,(R Z7603 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z293,(R Z4818 u76 76),Z293,Z293⟩,⟨(R u57 Z1248 57),Z5659,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6828,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3670⟩,⟨⟨(R Z514 u3 3),(R Z5000 u60 60),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1564,(R Z5806 u63 63),Z1564,Z1564⟩,⟨Z2769,Z6986,Z2769,Z2769⟩,(R Z3983 u76 76)⟩,⟨⟨(R u112 Z799 112),(R Z5301 u60 60),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u35 Z1824 35),Z6296,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u57 Z3033 57),Z7323,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4311 u63 63)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4694,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5472 u63 63) u91 91),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6754,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3470,Z7696,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4857 u60 60) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1337 u74 74),(R Z5685 u60 60),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u57 Z2512 57),Z6860,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3715⟩,⟨⟨Z599,Z5043,Z599,Z599⟩,⟨(R u35 (R u1 Z1672 1) 35),(R (R Z5862 u60 60) u63 63),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R u120 Z2852 120),(R (R Z7029 u104 104) u116 116),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z4056⟩,⟨⟨(R Z885 u20 20),Z5352,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1898,Z6400,Z1898,Z1898⟩,⟨(R u126 Z3198 126),(R Z7448 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4400⟩⟩,⟨⟨⟨Z141,(R Z4742 u76 76),Z141,Z141⟩,⟨Z1129,Z5521,Z1129,Z1129⟩,⟨(R u108 Z2282 108),Z6776,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3545,(R (R Z7761 u104 104) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z343 7),(R Z4879 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1397,(R Z5723 u60 60),Z1397,Z1397⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6915 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3775⟩,⟨⟨(R Z651 u79 79),(R Z5214 u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1739,(R Z6024 u116 116),Z1739,Z1739⟩,⟨(R u120 Z2908 120),Z7221,(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z4207⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z5373,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1931,Z6484,Z1931,Z1931⟩,⟨(R Z3261 u128 128),Z7512,(R Z3261 u128 128),(R Z3261 u128 128)⟩,Z4499⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4788 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5558 u63 63),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2344,Z6806,Z2344,Z2344⟩,⟨Z3596,(R (R Z7846 u104 104) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z430 65),Z4940,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,(R Z5766 u60 60),Z1485,Z1485⟩,⟨(R (R Z2664 u99 99) u116 116),Z6949,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3835⟩,⟨⟨(R Z703 u74 74),(R Z5266 u60 60),(R Z703 u74 74),(R Z703 u74 74)⟩,⟨Z1760,Z6194,Z1760,Z1760⟩,⟨(R u121 Z2955 121),Z7262,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4268⟩,⟨⟨(R u84 Z1013 84),(R Z5396 u63 63),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1981 7),(R Z6596 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3357,(R Z7564 u116 116),Z3357,Z3357⟩,Z4555⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25420 ok25420)
