import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s14819 : Store4 := (node (node (node (node (node (lf 90117) (lf 91880723694654925561987088) (lf 16040911055) (lf 5682263784414951669772)) (node (lf 1187975) (lf 69823216705591) (lf 3211535) (lf 1187975)) (node (lf 6862900449933387776138) (lf 1663051) (lf 3408249) (lf 6862900449933387776138)) (node (lf 127005875298467) (lf 12913288357932668928030) (lf 1035927976698888232) (lf 127005875298467))) (node (node (lf 1204363) (lf 169328347856932) (lf 1859795) (lf 1044928581433901068)) (node (lf 3288473609) (lf 9371806279240076607646) (lf 3178785) (lf 3288473609)) (node (lf 6375596059) (lf 14027448519) (lf 9060483112) (lf 6375596059)) (node (lf 12550774955) (lf 1859779) (lf 94563637755948) (lf 12550774955))) (node (node (lf 319495) (lf 135802505322647) (lf 25233924214) (lf 8781541988576371720240)) (node (lf 1812127763) (lf 7121298999747529801888) (lf 3391797) (lf 1812127763)) (node (lf 87046201075363972919787536) (lf 1728663) (lf 125353386082400) (lf 87046201075363972919787536)) (node (lf 130304007577765) (lf 131407277777095) (lf 105558754033728) (lf 130304007577765))) (node (node (lf 1155211) (lf 105016045559979) (lf 1153061708850118846) (lf 1155211)) (node (lf 84022336846697872777953286) (lf 1468229558850871302) (lf 3293511) (lf 84022336846697872777953286)) (node (lf 55528357437477) (lf 122610245001371) (lf 85767544733724) (lf 55528357437477)) (node (lf 7449468967) (lf 16040878283) (lf 1103463281961631756) (lf 7449468967)))) (node (node (node (lf 155659) (lf 105564995961004) (lf 1144045712428351662) (lf 6272559594774731063308)) (node (lf 1302667) (lf 106115691405495) (lf 3326223) (lf 1302667)) (node (lf 88521223397517) (lf 1695823) (lf 3219847) (lf 88521223397517)) (node (lf 1035927981531652230) (lf 140202699612319) (lf 6443073576) (lf 1035927981531652230))) (node (node (lf 1597603) (lf 34638307581975) (lf 2007269) (lf 7305703374689027883040)) (node (lf 5436219409) (lf 175926223028256) (lf 3211559) (lf 5436219409)) (node (lf 10805829787) (lf 14966972619) (lf 9328918580) (lf 10805829787)) (node (lf 1417261) (lf 195719848542244) (lf 1026915281094344748) (lf 1417261))) (node (node (lf 1368199) (lf 9076653869361651925142) (lf 2007277) (lf 1368199)) (node (lf 12013756563) (lf 9445602264933327044768) (lf 3162431) (lf 12013756563)) (node (lf 105563922088080) (lf 1630359) (lf 139647037456480) (lf 105563922088080)) (node (lf 8707709976289488486540) (lf 128108608413863) (lf 6443139148) (lf 8707709976289488486540))) (node (node (lf 42334217805837) (lf 855787295844221082) (lf 3187075) (lf 42334217805837)) (node (lf 100615985488019) (lf 15637995717) (lf 3277151) (lf 100615985488019)) (node (lf 125355869642914) (lf 120410617757850) (lf 85769960718364) (lf 125355869642914)) (node (lf 12819243183) (lf 130857723248842) (lf 1103492969312894996) (lf 12819243183)))) (node (node (node (lf 548883) (lf 3691421747) (lf 24696717360) (lf 7231790286609372577804)) (node (lf 1433735) (lf 140200686117047) (lf 3277079) (lf 1433735)) (node (lf 846764701413179532) (lf 7449747535) (lf 9060024331) (lf 846764701413179532)) (node (lf 26940786663433) (lf 53332689952801) (lf 6443139112) (lf 26940786663433))) (node (node (lf 4630585349) (lf 105015777091751) (lf 8523800679) (lf 127555698196516)) (node (lf 11879456905) (lf 106115691389089) (lf 3326247) (lf 11879456905)) (node (lf 10671579287) (lf 16040845519) (lf 102263641866298) (lf 10671579287)) (node (lf 26941055082509) (lf 9003074083391570215076) (lf 8053751860) (lf 26941055082509))) (node (node (lf 79790579942186610048679940) (lf 12886417590) (lf 69826438225983) (lf 79790579942186610048679940)) (node (lf 29139004497941) (lf 13624713411) (lf 3350935) (lf 29139004497941)) (node (lf 2886000675) (lf 16577716423) (lf 1035930175722176536) (lf 2886000675)) (node (lf 3288719403) (lf 131407143297191) (lf 125351037239372) (lf 3288719403))) (node (node (lf 385041) (lf 12953559227) (lf 3482023) (lf 385041)) (node (lf 1269787) (lf 15637995657) (lf 3457381) (lf 1269787)) (node (lf 1368103) (lf 794709) (lf 94564442800168) (lf 1368103)) (node (lf 16040452267) (lf 1941733) (lf 134705745002532) (lf 16040452267)))) (node (node (node (lf 1335429) (lf 12282388643) (lf 2007219) (lf 8191020978444014092300)) (node (lf 1695919) (lf 140200551866527) (lf 3244315) (lf 1695919)) (node (lf 4228128799) (lf 6375989319) (lf 85771235786780) (lf 4228128799)) (node (lf 90067113590792198824411146) (lf 1876195) (lf 125352379449384) (lf 90067113590792198824411146))) (node (node (lf 13221798021) (lf 105015642841255) (lf 2023655) (lf 127555698294832)) (node (lf 14027202705) (lf 106115557171377) (lf 3309867) (lf 14027202705)) (node (lf 14966579351) (lf 1794259) (lf 9328820300) (lf 14966579351)) (node (lf 97318390292621) (lf 131407277777123) (lf 100062001266742) (lf 97318390292621))) (node (node (lf 79174032212100) (lf 1573049) (lf 140204310388959) (lf 79174032212100)) (node (lf 10470203538) (lf 125357547602052) (lf 3162439) (lf 10470203538)) (node (lf 12013854883) (lf 1108007568218308758) (lf 85769960357916) (lf 12013854883)) (node (lf 3154468903) (lf 15638257893) (lf 125351037239380) (lf 3154468903))) (node (node (lf 647199) (lf 12953559197) (lf 3260681) (lf 647199)) (node (lf 102814874558611) (lf 1712265) (lf 3457393) (lf 102814874558611)) (node (lf 88858040197222780681601030) (lf 696349) (lf 6442876968) (lf 88858040197222780681601030)) (node (lf 1450033) (lf 8523735143) (lf 7305703361494888349704) (lf 1450033))))) (node (node (node (node (lf 155653) (lf 106114751783085) (lf 16040911023) (lf 5903624713299868942348)) (node (lf 1302673) (lf 69823216705567) (lf 3244303) (lf 1302673)) (node (lf 8043492070650799079562) (lf 12175256455500754599946) (lf 3473785) (lf 8043492070650799079562)) (node (lf 819750800901554310) (lf 12913288357382577569822) (lf 1026922976333217832) (lf 819750800901554310))) (node (node (lf 1335435) (lf 169328347856916) (lf 1859763) (lf 1044931879968833548)) (node (lf 5435957257) (lf 1581121) (lf 3244321) (lf 5435957257)) (node (lf 4228112407) (lf 14966989007) (lf 126453166161960) (lf 4228112407)) (node (lf 12550791339) (lf 1859747) (lf 94564443062316) (lf 12550791339))) (node (node (lf 581639) (lf 135801968320663) (lf 3080313) (lf 1071984266475061296)) (node (lf 10403111059) (lf 9445602264933595545776) (lf 3473717) (lf 10403111059)) (node (lf 106113677910173) (lf 1827015) (lf 126452897726560) (lf 106113677910173)) (node (lf 6936768500368374268044) (lf 131407277777063) (lf 105559559340096) (lf 6936768500368374268044))) (node (node (lf 1269899) (lf 105015911276699) (lf 1153061708849987774) (lf 1269899)) (node (lf 10256524826167014998022) (lf 12027736546106338197510) (lf 3342663) (lf 10256524826167014998022)) (node (lf 55528894308389) (lf 120410684874907) (lf 85768350040092) (lf 55528894308389)) (node (lf 7449600047) (lf 16040878251) (lf 1103472078591655956) (lf 7449600047)))) (node (node (node (lf 286731) (lf 97318457409680) (lf 7449747505) (lf 6493920523659648335884)) (node (lf 1433739) (lf 106115691405487) (lf 3162391) (lf 1433739)) (node (lf 846764701413228692) (lf 5436465227) (lf 3416479) (lf 846764701413228692)) (node (lf 8486322024707295297670) (lf 17114587343) (lf 125351037075496) (lf 8486322024707295297670))) (node (node (lf 7158066364012550996100) (lf 11437512784544503578662) (lf 8523817079) (lf 1044926384021225508)) (node (lf 10805715085) (lf 106115691421881) (lf 3227943) (lf 10805715085)) (node (lf 10805829783) (lf 16040714443) (lf 100064618610742) (lf 10805829783)) (node (lf 26941055131685) (lf 128108474425509) (lf 5637767220) (lf 26941055131685))) (node (node (lf 1630343) (lf 9076626847213796245654) (lf 1941693) (lf 1630343)) (node (lf 14161240211) (lf 4765294659) (lf 3244351) (lf 14161240211)) (node (lf 1335331) (lf 2023575) (lf 85769960259608) (lf 1335331)) (node (lf 8707709974640019669132) (lf 131407143526599) (lf 125351037141068) (lf 8707709974640019669132))) (node (node (lf 95118293082253) (lf 855787295844155546) (lf 3252619) (lf 95118293082253)) (node (lf 819742003734659206) (lf 1712327) (lf 3318163) (lf 819742003734659206)) (node (lf 1026915284114751620) (lf 794715) (lf 1026906483659112476) (lf 1026915284114751620)) (node (lf 16040468655) (lf 130857723248810) (lf 1103496267847827476) (lf 16040468655)))) (node (node (node (lf 548899) (lf 3959857203) (lf 811059) (lf 7305577262904345001996)) (node (lf 1695879) (lf 140200686117039) (lf 3293463) (lf 1695879)) (node (lf 1302559) (lf 5302214727) (lf 9060483083) (lf 1302559)) (node (lf 26940786647049) (lf 1859683) (lf 119853210615848) (lf 26940786647049))) (node (node (lf 11074117765) (lf 105015777091735) (lf 17114783975) (lf 1044931881713664038)) (node (lf 14026940553) (lf 141300197744825) (lf 3457321) (lf 14026940553)) (node (lf 12819095707) (lf 8781650092566125297862) (lf 102263910301754) (lf 12819095707)) (node (lf 1351106279510458404) (lf 1892455) (lf 125352379449396) (lf 1351106279510458404))) (node (node (lf 9739988966106397196292) (lf 12886417590) (lf 1720444884563640382) (lf 9739988966106397196292)) (node (lf 46731190542357) (lf 14161584323) (lf 3408193) (lf 46731190542357)) (node (lf 11208532131) (lf 14966907031) (lf 8053751832) (lf 11208532131)) (node (lf 3288719399) (lf 9076870068535266394310) (lf 8053850188) (lf 3288719399))) (node (node (lf 647185) (lf 12685107373) (lf 3178761) (lf 647185)) (node (lf 50031738740763) (lf 1908933) (lf 3457383) (lf 50031738740763)) (node (lf 56628003282983) (lf 794701) (lf 94566053412904) (lf 56628003282983)) (node (lf 12819226791) (lf 1941677) (lf 5460866824533992112136) (lf 12819226791)))) (node (node (node (lf 1597573) (lf 12282388627) (lf 2023651) (lf 1044916486805815308)) (node (lf 7600842271574581133446) (lf 7084410014100092207262) (lf 3277083) (lf 7600842271574581133446)) (node (lf 6375612447) (lf 7449731143) (lf 94567328481320) (lf 6375612447)) (node (lf 10994466657705893576714) (lf 15369789635) (lf 1144039658134208552) (lf 10994466657705893576714))) (node (node (lf 1105927) (lf 100617327796375) (lf 16577781943) (lf 7305793455477668479024)) (node (lf 7674638256168252833928) (lf 106115288670369) (lf 3457325) (lf 7674638256168252833928)) (node (lf 14966841503) (lf 1728707) (lf 119856096297044) (lf 14966841503)) (node (lf 130304007577771) (lf 128108608643271) (lf 102260219150394) (lf 130304007577771))) (node (node (lf 221195) (lf 1531963) (lf 140204310388927) (lf 221195)) (node (lf 10000416900) (lf 1630279) (lf 3211591) (lf 10000416900)) (node (lf 15235080355) (lf 1794139) (lf 85767007666204) (lf 15235080355)) (node (lf 4228243499) (lf 15638249700) (lf 8053850196) (lf 4228243499))) (node (node (lf 647215) (lf 12684992669) (lf 3293449) (lf 647215)) (node (lf 120409073885339) (lf 15638077577) (lf 3482023) (lf 120409073885339)) (node (lf 88859811084653856798556166) (lf 630813) (lf 8053489704) (lf 88859811084653856798556166)) (node (lf 35737416605737) (lf 7449927759) (lf 1044931879700398088) (lf 35737416605737))))) (node (node (node (node (lf 286725) (lf 106114751766673) (lf 17114718415) (lf 6051198665889813790732)) (node (lf 1433745) (lf 96111964126363120197550110) (lf 3260687) (lf 1433745)) (node (lf 8043618172539877081226) (lf 981897982089117834) (lf 3539321) (lf 8043618172539877081226)) (node (lf 1035923583015338118) (lf 17114587355) (lf 5637767208) (lf 1035923583015338118))) (node (node (lf 1335443) (lf 169328347742228) (lf 1728691) (lf 7674737324360576057356)) (node (lf 3288604689) (lf 35738356162593) (lf 3277089) (lf 3288604689)) (node (lf 6375596055) (lf 16040730831) (lf 94567060471852) (lf 6375596055)) (node (lf 12550758563) (lf 1876069) (lf 94566053675052) (lf 12550758563))) (node (node (lf 1122439) (lf 7010591510958326464662) (lf 2105589) (lf 1122439)) (node (lf 12013723795) (lf 9445602264933595545760) (lf 3359031) (lf 12013723795)) (node (lf 106113677893777) (lf 1826967) (lf 9060679776) (lf 106113677893777)) (node (lf 8707709976289488486564) (lf 135805324288199) (lf 105559559405632) (lf 8707709976289488486564))) (node (node (lf 1400971) (lf 105015911211163) (lf 17249067201) (lf 1400971)) (node (lf 10256632915856673923078) (lf 1892551) (lf 3195211) (lf 10256632915856673923078)) (node (lf 55528894341157) (lf 122060489244874) (lf 1026906483658948636) (lf 55528894341157)) (node (lf 11879702699) (lf 16040681643) (lf 1103478675661520916) (lf 11879702699)))) (node (node (node (lf 548875) (lf 105564995960976) (lf 24696963152) (lf 828743704692031500)) (node (lf 1695883) (lf 106115691405471) (lf 3211543) (lf 1695883)) (node (lf 846764701413228684) (lf 5436465223) (lf 3359103) (lf 846764701413228684)) (node (lf 26940786663461) (lf 17114587295) (lf 8053686312) (lf 26940786663461))) (node (node (lf 1089541) (lf 101717107957927) (lf 8121147495) (lf 1044928583044513828)) (node (lf 11879456909) (lf 106115691421857) (lf 3260711) (lf 11879456909)) (node (lf 12819112095) (lf 14966972615) (lf 100064887046198) (lf 12819112095)) (node (lf 26941055131661) (lf 128108474179749) (lf 6443073588) (lf 26941055131661))) (node (node (lf 1122313) (lf 9076653869361651826838) (lf 140753864851644) (lf 1122313)) (node (lf 7748434236364146507923) (lf 5033730115) (lf 3277119) (lf 7748434236364146507923)) (node (lf 2617548835) (lf 14967005383) (lf 102258474024984) (lf 2617548835)) (node (lf 8707709976289488437388) (lf 135805726941383) (lf 8053751884) (lf 8707709976289488437388))) (node (node (lf 95118293049477) (lf 846779546229620890) (lf 3318163) (lf 95118293049477)) (node (lf 18143619768341) (lf 15638077639) (lf 3342687) (lf 18143619768341)) (node (lf 125355399856260) (lf 745557) (lf 837764092583575592) (lf 125355399856260)) (node (lf 11745452199) (lf 129757540335786) (lf 1103503964429336596) (lf 11745452199)))) (node (node (node (lf 1138821) (lf 3959873587) (lf 2023669) (lf 7453151215494289850380)) (node (lf 1433759) (lf 140200686117023) (lf 3326231) (lf 1433759)) (node (lf 2214846491) (lf 6375989323) (lf 9060483096) (lf 2214846491)) (node (lf 1333091880732508196) (lf 6913040483) (lf 125351037239336) (lf 1333091880732508196))) (node (node (lf 11074183301) (lf 101717107859607) (lf 2089207) (lf 127555698212902)) (node (lf 11879587985) (lf 106115691323553) (lf 3162411) (lf 11879587985)) (node (lf 14966579355) (lf 1712209) (lf 105562176749632) (lf 14966579355)) (node (lf 97318390292645) (lf 61029808136231) (lf 100061195894838) (lf 97318390292645))) (node (node (lf 9740061023700435124228) (lf 1515702) (lf 141304358887615) (lf 9740061023700435124228)) (node (lf 46732801155093) (lf 15235326147) (lf 3522881) (lf 46732801155093)) (node (lf 11476967587) (lf 16577716375) (lf 85767007567900) (lf 11476967587)) (node (lf 4228259887) (lf 9076843046387410583718) (lf 1144039658134208588) (lf 4228259887))) (node (node (lf 253963) (lf 12685107357) (lf 3211529) (lf 253963)) (node (lf 85232590957989897410068490) (lf 15637979273) (lf 3285391) (lf 85232590957989897410068490)) (node (lf 56628540153895) (lf 794653) (lf 1144008871808172072) (lf 56628540153895)) (node (lf 16040452263) (lf 15906676909) (lf 1044925282630533128) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 12550824099) (lf 2023635) (lf 8781316788803793485836)) (node (lf 1187857) (lf 9371810785588751483038) (lf 3293467) (lf 1187857)) (node (lf 2080595991) (lf 7449862223) (lf 100059182333963) (lf 2080595991)) (node (lf 10994520702001000833034) (lf 15369789603) (lf 94566053478444) (lf 10994520702001000833034))) (node (node (lf 73735) (lf 105015642742935) (lf 2023607) (lf 7674737344151785357360)) (node (lf 1204243) (lf 141300197695665) (lf 3244337) (lf 1204243)) (node (lf 1318945) (lf 1728659) (lf 9060483156) (lf 1318945)) (node (lf 103915460059301) (lf 128108608643239) (lf 102261024456762) (lf 103915460059301))) (node (node (lf 352267) (lf 34638576050203) (lf 140203773386943) (lf 352267)) (node (lf 10470203524) (lf 1468216364241534982) (lf 3227975) (lf 10470203524)) (node (lf 1351717) (lf 52232909840411) (lf 85768349843484) (lf 1351717)) (node (lf 7449468971) (lf 16040960227) (lf 1144039658134208608) (lf 7449468971))) (node (node (lf 81605370723245044590002182) (lf 1564735) (lf 3326217) (lf 81605370723245044590002182)) (node (lf 120409073901723) (lf 1908873) (lf 3252619) (lf 120409073901723)) (node (lf 88859811120685952419553286) (lf 1826911) (lf 139646432870440) (lf 88859811120685952419553286)) (node (lf 3288703017) (lf 13503584176538181550126) (lf 127555697967112) (lf 3288703017))))) (node (node (node (node (lf 548869) (lf 864788446912544912) (lf 17114718383) (lf 6124985642184786214924)) (node (lf 1695889) (lf 96114251527134608588390430) (lf 3293455) (lf 1695889)) (node (lf 1286173) (lf 44535388921869) (lf 3187075) (lf 1286173)) (node (lf 1035927981061849222) (lf 140202699612367) (lf 119852807847976) (lf 1035927981061849222))) (node (node (lf 1597587) (lf 1499191) (lf 1108019663920054450) (lf 7305703369191469744150)) (node (lf 5436088337) (lf 175926223028272) (lf 3162407) (lf 5436088337)) (node (lf 6375858207) (lf 13893198023) (lf 9060483124) (lf 6375858207)) (node (lf 6862972516324592599178) (lf 195719848542276) (lf 94564443127852) (lf 6862972516324592599178))) (node (node (lf 1237127) (lf 9076653869361651925158) (lf 2105533) (lf 1237127)) (node (lf 14161207443) (lf 9445602264933595480224) (lf 3391803) (lf 14161207443)) (node (lf 864779649745649808) (lf 2023623) (lf 9329115232) (lf 864779649745649808)) (node (lf 8707655931444491223180) (lf 135805324288167) (lf 119852807913548) (lf 8707655931444491223180))) (node (node (lf 1663115) (lf 855787295844221098) (lf 17249059008) (lf 1663115)) (node (lf 10256632915856606773254) (lf 1630405) (lf 3342667) (lf 10256632915856606773254)) (node (lf 94569074278532) (lf 122060489244826) (lf 85768350105628) (lf 94569074278532)) (node (lf 11879702695) (lf 15235375275) (lf 1103486372243030036) (lf 11879702695)))) (node (node (node (lf 286739) (lf 105564995944592) (lf 24696963120) (lf 7010429357724455305228)) (node (lf 1302663) (lf 140200686117051) (lf 3227927) (lf 1302663)) (node (lf 846763051944411276) (lf 6376005711) (lf 3383707) (lf 846763051944411276)) (node (lf 22542605918217) (lf 1144036915530023070) (lf 139646433067048) (lf 22542605918217))) (node (node (lf 2483101701) (lf 101717107957911) (lf 8121147447) (lf 1044931881579446308)) (node (lf 10805715081) (lf 106115691389105) (lf 3309863) (lf 10805715081)) (node (lf 14966595743) (lf 16040714439) (lf 102263910203450) (lf 14966595743)) (node (lf 24741897609229) (lf 9003074085041039229092) (lf 6443139124) (lf 24741897609229))) (node (node (lf 22541666230281) (lf 9076653868811560468630) (lf 2089087) (lf 22541666230281)) (node (lf 1220629) (lf 5033746499) (lf 3309887) (lf 1220629)) (node (lf 2885984291) (lf 14161600663) (lf 8053489688) (lf 2885984291)) (node (lf 1433647) (lf 135805726941351) (lf 119853210615884) (lf 1433647))) (node (node (lf 253969) (lf 855786745484361882) (lf 3350935) (lf 253969)) (node (lf 18143619768329) (lf 1908935) (lf 3391845) (lf 18143619768329)) (node (lf 125355869642884) (lf 745549) (lf 94563100622888) (lf 125355869642884)) (node (lf 12819226795) (lf 130857051963562) (lf 1103512760522489876) (lf 12819226795)))) (node (node (node (lf 1204357) (lf 12550856883) (lf 2007267) (lf 7674512144379207122956)) (node (lf 1695903) (lf 140200551866551) (lf 3195163) (lf 1695903)) (node (lf 2214846487) (lf 7449731147) (lf 85771235721244) (lf 2214846487)) (node (lf 1400875) (lf 15504023779) (lf 139646433230888) (lf 1400875))) (node (node (lf 13221666949) (lf 135802102669479) (lf 17114783927) (lf 1044931881982099498)) (node (lf 14027071633) (lf 141300197744801) (lf 3195179) (lf 14027071633)) (node (lf 12819095703) (lf 6510223437) (lf 9060384844) (lf 12819095703)) (node (lf 103915728511147) (lf 13208400242012121219110) (lf 100062001201206) (lf 103915728511147))) (node (node (lf 9740061028098951421958) (lf 12886417590) (lf 141304358756543) (lf 9740061028098951421958)) (node (lf 46732801187861) (lf 1613893) (lf 3547567) (lf 46732801187861)) (node (lf 11476983971) (lf 16577519767) (lf 85767544438812) (lf 11476983971)) (node (lf 7449485359) (lf 9076870067985174806694) (lf 119853210615892) (lf 7449485359))) (node (node (lf 385055) (lf 12953559213) (lf 3227913) (lf 385055)) (node (lf 102815008792731) (lf 1908945) (lf 3309935) (lf 102815008792731)) (node (lf 56628540203047) (lf 696397) (lf 5100699688) (lf 56628540203047)) (node (lf 16040583343) (lf 1957999) (lf 1044926382142177288) (lf 16040583343)))) (node (node (node (lf 1597575) (lf 12550824083) (lf 2023603) (lf 1044925282898968588)) (node (lf 2214731785) (lf 9371810785588483047582) (lf 3326235) (lf 2214731785)) (node (lf 4228112411) (lf 14027448523) (lf 102263909990440) (lf 4228112411)) (node (lf 10994520702000933650442) (lf 1892579) (lf 1144008871808237612) (lf 10994520702000933650442))) (node (node (lf 188423) (lf 135802505322663) (lf 25233924214) (lf 1044943977012838448)) (node (lf 1543675923) (lf 141300197695649) (lf 3309873) (lf 1543675923)) (node (lf 87045020344130017658339344) (lf 1728711) (lf 9329115220) (lf 87045020344130017658339344)) (node (lf 130303739125925) (lf 135805726957799) (lf 102261024522298) (lf 130303739125925))) (node (node (lf 614411) (lf 1414164371814629402) (lf 1153061708850118878) (lf 614411)) (node (lf 30238650343447) (lf 12027736546106338197510) (lf 3260743) (lf 30238650343447)) (node (lf 29140078370853) (lf 122610245066907) (lf 85769960456220) (lf 29140078370853)) (node (lf 4228243495) (lf 16040960203) (lf 1103463281693196296) (lf 4228243495))) (node (node (lf 1187979) (lf 35738356244535) (lf 3162383) (lf 1187979)) (node (lf 120409073868947) (lf 1044949476048404616) (lf 3375481) (lf 120409073868947)) (node (lf 88859811120685952352403462) (lf 12913153249393756454942) (lf 837769590141796392) (lf 88859811120685952352403462)) (node (lf 4362477609) (lf 17114718439) (lf 5534689831825006821388) (lf 4362477609))))))
set_option maxRecDepth 524288 in
private def p14819 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a8c33986a5001605ea389c0610156026a388c2e30dbe0152387c12f016e13f232ec03f09ea1974073428583aa0a94142470d885205b21f4c39f07d11c2e0ea82a5090e0b24142470980620b8c1e6c6df00a50e8e06184ce87430e8c1d043cb87960f34213470789c60b72242c05d03b60974242470583d20abc3814675829a1b0433a81788e0702e41064701808e04dc04d42b98572113237fc6ad002e195a37bc29d053e09d437b46fd83d6082a37dc1e90d711be623284608def085c13646f5855e07a4106428d851a026a379c1e902761b1232cc13b0cb11bc61f981ca8dd30cc4374465983ee1962374c45d0dd11bbe1d5842689a7089c14d42a78442143c26982a68ddb135c244847309c60154375c00705b91ba60fb840888af115c22646e784b60a6a372c2cb05c51b6e1588250838f10d422f41c3838e112c0e146d188ba07dc14f42d584b60a8c14d42d385aa0b4c21346c980a219dc34446c383ee115414f46ab895a196c073424d81de1a22122c245083e0932350c6a105c51a7606080e689070124241416f808205ba0bec04102f911b6189846c88d3010c234468f822e1a3a0ccc05d03311a6e02f86da8a0f0c7436444fb83be1b4227bc0430d5513d618a869c81c7045c07144f3822e1a6a16fc30d05bd015601e805480a300f40284053807a014a02bc03d00ad05e60208178833701740cd40f580b603d216ec04305b90b8e02182e285c3010c170417f808205fa0bdc04102f5039e01f80e681cb00fc07240e1807e03820cfc05d033d0c0e02f8302833b01740ce44d78a0e1b0a26ac4d709a913c627d84f289db13ec27844d189a213b2275c4eb09ed13a627a84e8894b13d4252413f813e00f409f46e384ba047c0ed82848ce301043384689818200fc34446b580921ad20d3c065034d06f603281bc860b019c18243af88520eba0c1c0490305062e024818a830f01240c34185809206120c4c0490311193e032864e81d7011c07543b188520ec2324c0630c91040e03181028203018c08046458092191209fc13f00a10e861d0802a897713ec25d44cf808e04ac075444783aa0294152820080b3011c095805886d30ce41b442c989d6133a160c2c9088e0b02273c4d109cd12de03181350d89121625b819e80fb121403e46c5817213f6191809a80b303ac00b8058891f07ac1064483807a01f401e848309fa123c36280e08dc3017423544dd80fa120c27e84dd0d951b7e26c847288db00f402f846d0d991b7624b84da8947128c0a046db859e0c0a0bec17d00f919c60ec86708db302e436b450989b6139628484e48daf01940f2809a88ff01f423f84830a0e13f423984dd00a6001c16e46d58092079c04d46d1823e016c36846d3845212ba368c0c10d9f08a423546cd861600f434e42df807a0b7a365c03d05c11226244807c8d9311441c146c78352082a071c03d01de038a362c22703051aee07786ba8d8711fc03e416f82de05ea360c03d031e00bc02844bd88ee12f234dc0ef013e06440e984ae8cf3044c041809508a20a1c151820c895f00f425384eb095e05e400780050cf1129e01e847b09261a6a0bec4a702f91afe01e80ef01c9133627a84cc840f06a410346bd8d32126225cc4eb0971138e26884e28d530abc1064481890201f209fc6a9027d1a2e0a9868a833309740cc44f9809213e2285c05d0331130628584c0898f142c26346bb807a027c08b813f01c2128e34c84a28d7302d410646b783ce083235ac1e7030512ce27d84b28cdf01f4337805289f3079c27c4487890e01f2111c66704451ace10982228d63084c1104059815e0162357c331071d1ab60238137046603aa340c19b096f01f434084b6896b141c25a46ab82a20ed40bf44ab89fa12aa354c4a308ef13f423b46a7807e038a34fc0ef027d11ae01f846a8d2b02dc0a446678cce10fa260c4c104411a4628484b6894f1a54255446f80821a7a236c4e300fa11bc2444469894e12bc234846d08e6138434846a5890601f2348c69100a91a8e27e84dc8d4312bc27584e08d3f05440bd469d859e0b8a34dc0510006038234bc69700f91a4e349807c8d3313f42474697891e1a5627e84828d27121432d80e088d701f4241846b091e039a25fc46d097d1a4600382de8917141c245467d807e19f2347c03f005e027c077868d80a201f4337c66f08e51a2e0f980490462060a24dc4f5093519d633a84a68d13047407046878a0e129a24bc509092d136628384d88d0b01f4241846b09ba0b72341c07d092e1a0628484808cff0ad414e467d818219ee03e848308d6123c0714491892213d4256467981c2014433bc48b0ceb141c239467388da12ba0b7c4af00fa11b4243416982d200640b7467182a205e2337c50708fd19b602481f309f3054c0c1447188e213e2335c0b10415041603181048c9710ac325466982b2056c21346678a02143e28584c0888310ac22044c58a1e13120d3c1ef034d06f60aa81bd034d19961a9834d0199198e02280b100b11986139826c8993141c264465f88ca09dc226465d89be196e27a8490878b0eec1e284268cb30cc404d4657808a016232ac0b505760832329c1eb0811194603382d1063e0c12327c157034d193621f83a90a0213be28584ee8c9710fc22984ff0a1b143c28646498196040a323c42f088119160ab81ed0315) (q (ReplayFast.packedGroup 6 0x176e0188052879b03bc39e865b01c6004400183cc84070814101809a8baf07ac3954295852a0a4c04d45d380d6179a20ec41d083e033219dc43d067515de1b9857684db018c032826c85a3019c16845c186e6170228bc3390a2d173609880c301d50b46168802a88ff07cc0c2421988760864213446782be1ac2125c24b018e109a220c08501060a721f5c43d0bdd086610c83ea845f08bc21343eb843600aa1b3c1f503090b060208750853310f419e821b084d0a36021847e84ff1cfc22041c982a21212084c27f054d007e13d839907e606841f58109003e03ec1b3826b03ee117409d86f6803f0e641f981a107d60fb4195830505a20ec4013801f00ce09ec14c828d00d6072405a872302210a66084842907e609ec233844c851b101c04d82990bad04261cc83f303420fac1f6832b00ce17342e9841f051a06841cc83f307da0fac19585cd04f603740338305003e0a2c13580f70136080c0e4810904aa0b02146c5cd04f603ec1b3826b0cb21ba41ec839685170a2c14645d781ee09aa2e9c06704f6198413380f701f60a2c04d801f0609173613d806b040a07222d2c08501060a7a2c9c5930b4917260b285c78ed6104c276459382c21632276c3a909da1d4a0d9c19703650dbe2c4836f0b250aa60b282a90b3d10460ff841086770cec21345af83fe103a2d5c37106e616aa2d6c5af06ee16b22b3c56706e20dcc2e645678bb60ddc2e9436d86da17241b9836b0b8d10362148566866f07f42eb421f866e103210ec21d043e00aa323c3e3084d17760a282c68baf1c9c22045c98bae0dbc2e4456382be158a260c165085710ac220864d0a02104c26045d582ca058c2b9456b8846099a2b2c56b06e60dd42b2456b8ba20dec2b5455d8bba0dcc2ea455b8ab616b41bd855c8ab70dcc1ba855a8b9f085c137436d86da0ddc1b885ce8553058c2ba413d827a0aa22b3c43d0e75036e06d86468ac70844110442584ea1092134c271042e0a2413445618ac61d142b083730acd1d161ba837b0b91158e1bb837106f2158a06dc2110e89006e013801b01b5117e232845e8edf10e41eb476d82ba0ec23b5c74508851da6015821f0bdf0cf421345ed867a03322f3c205039911462f685e708a217ba218c3f908611a5e01f8696890b047c242473d81461cf232ec1250cb911b6051846c838b0fcc0e24539824214e2397c31b0e5d1cb60f4872c8333076c0cc450786261a6a27bc1270a0d13d60ee84f68843010c27a43ad80720eb209ac1350841040e09a81028ecf07ac32a46d182761b4237fc0b10dfd0d7e232835e820b04d40824417877a105a0dec1ef0379193e0f6864e8ecb0ed434e442581f60d9e1b3842504d91d8e0a98182848f085c123435f85220d7a3b0c1e7031111fe23f8001001a0f3237cc4350df11c9626b800d05b90ebe1cc83f1075d1046208872508851d7e050869c888f06ac223469d8e221a723aec331027611741c7452d82a214b2082c0cb02090eb60da83ad02aa05aa3adc2a1053e09c4136442186520d841c7441b81861ab21e9c43907a507160d081c4882f106c20b84210cd21d660f381848d7b1af407a43a7885a0e541d3843e8a8f0ed42a3410386c2040a0dec2610379029608b80a48eaf089c38e40a5814a19ea3aac22909e50d6621c83588ea7140c22142bd8e860ae615e82b886ff13441bf4751814206440e9874f89ae19ec239800300a11d360a8816e88df07642374675831e19d23a5c0fb042e09a214bc437052d17ee26f86a30cb61a9400486a68bef17ec2fb46d383be1b4a3a4c08f010205223a3c48b01c119f608e867c8e8b130428047118026001438846c184ea1d120bbc6c108e605dc26b42a784220a9a384c2cb0e1105d6295854302ea1482355c6ab02fd17ee0c685fa8e8b03ec08547438122020410642978092011c14b8217049d1d0600982e2872f012c024839707a91cf623c84df05ba001c029428582320a1234ec46902f5199e0a6854783c205ea29fc3c90e6511860f681bb04150d7e21b8460820b0d7c082453b8cd2060a29cc35d01e914ce08e869c8a5f00fc09284868a5b07640bf45298246039a06ec27101b9008e02481850046026a1d3c50109de0e9a28cc2710899145e21e842686d310dc148873c821f043c29983710a5d043e087854706e214fa087c369021e145c28c837b0a7114661b4810f06f2145e28c83770a2d043e296842f04f20184031810f019e14a433386b286d30dc41b583690a750a06140864a8e7f140428786b08e7b119423143b98772109a386c27700c2005403280230cbe1c340e5473b872e109a1b4c06700c60da2086c06100c6043239cc1ed02ae061239bc67701c11cd60f3873382a60612284c313059e0b8c2848302862f0c5c398c2cf076a0b8a397c3b505c1114e0998265020110c621884528e5b02d4096809a8e5702d4097809a8e5307941054727881e1c962388502879b0f3416e40b7860a0fba055c0b70156185a128c22704a11c8e01a80da817f02fc06086008cf700fc33d416d80720eb40b64721807200aa38fc1d1029e06ac0cd4697822e1a5c072471d826609940f7829a841f09940d34209841e021410440dd8512085c13340d981ba005c06c471b887a09221cec1a10cc10e6e1ce839b00550aa613e82a88e3306841f547178342099a38ac04109c2) (ReplayFast.packedGroup 6 0x193430543d381de180c306861b012a1954305840b05f70bdc30b415b844e0e4c30481dd00ba02540c181530c0a056c0c483f70226179c19f861306361434053861705f60f4a2f3c5f30d1e186c18d83c90c250ede30d85f3013e183c0898095007a179c113876307260624302860907920f0c309861d063617d423b83b68bcf186c2f9809f0c1e02542f0816d0c0a064c305867f0c3a078c2f386130792061439c86090a42017430c831d0d2d19fe041809507861bf4106873904ee1bc22f3c11303c60c6c2f3869700ba19e6006860905c60ecc39c416d8c3617cc04f809502a614fc399861307660f0c30e831b0e1205b430843a5874a181233bc39300ba1822241c1b504150306060805b02260254241466f844e060a318c1dd0c3a074430586270c6119860ea81e30c16187405c83250da919661d986ca8c970e4c304464383ce1cd40c485cd0c0919061f286088c7f0024070417f824600fc114863d0d4a11ac255800f02fd18f6004800b0d5514ce0e781e703d2181c3078151045205fc24885328c770a9426b84a1090e0b241138235050a1b8c2ff825b0c0203bc2fd851b017a17da31ac117023208f62ff823d0c1d0fee05c8617061a0c3c1fd86128c6302c42f980b50c0602e430b809d010a18c430386350c66061231cc6770d7d18d604e80b10be602e430b80b50c0618c430380850c72184c31a81848c7302d430180b10be602e430b809d079918d604e80b10be602e430b80b50c0618c419f86068c671784186830f0c26148430c463180ba03bc08b81d9031e19d434786d3044e0c3c188860d0c1e186430e82af0da118ae077850b81d617fa16ac1d10356080416a850a87470494090811b0bfe18041d186028c5314c432286278786186a175c2eb0c2d1896306868b0c0917f617e861a808b0114058809a8bf3096c2fbc107020117d602e81db0d49175e0e981d90c161b6430445cd831e16ce30682350c0d0b4e16987208b5f01242f083a500a218140168153006200ac16986108af7183411a85fe8ad3102c305455f835618222a4c0af015617cc0c9802f0a7915160ab815304e61bc22a1c2af0c190cfe2f0815b02b20cfa14bc319052e18622a0c40b0c2d14f605180548a6b08d4306453184621832295c05d0e99149e11385258c121c7430044fd8322186c2f9840b05f6185a054c0a903c20644208429786260c3430a861700ce0a5a1fdc3530c310efe165860c87731a8c170439783ee117427e42cb8596180c26780c30c02047c17ac6db0c1d0bc6205861c859704542e6860080b3186c17a861105e20bec3098397076a0b2c35082f50c2201740f08041076a13d418d82cb044e0164301860d0dfe183c17d82e307f6185a13dc3b505960c6c171426184c209ec0d34347877e0ee2035c27b00d6044219fc347067e109a290c34d06a219a228dc09f0d3d14561ab84268a271ce439a81ca8a1b19ec2f3801180220b7227fc6310c6a063c2fe44fd88460f8c3ad426d84e209b2086c27b021910860458089021e0a6a1fdc4e307f5104e138826a870b108436e8538838f0e140e3422188260882278c0fb04d113b636f8280898b068406e44bd82aa00e206ac56901aa157a172c2e50edd09fe0b1827e89670da421b835e87af109c1eb866903e608e40c140298052060a251c1630b8d118e1ff835e886f0cc42eb4433886a0e34231443186620ca41f4442b885617dc2fa442b885606440c7862e885718ac0c98632883f0d0429d4201874a064c100441186361d92207c2bb091d0fee08c80a7091106363188639031a18d21fcc465052a118a1ecc5990af605942b943d582be05842d943a5805e0e921dbc02f00a50e9e0c48185046e19a2100c4bd04010e960c98050872f0c4418d8624872b045c07684a301c103b6076860c8727055c0f68182866f0034009816e860b0ca4182403980720b4216bc1d30ebd0ade096867e855b019403081c30a350a5e0598045027613f2140c31304570b3c16e4215856e0ab422641ff824a039a0bac0a100a9024e1b8803b8a42149c04981ff02ea0f642a081630a8a00ec1ff842b0a9107fe2a2809300760fdc20f843b086614ac2a482810c960cdc298827d0a4a09cc38b41758a8a149c049804b00920f541cb83930a82058c27640938a8a150c01d83f7085a10fc2818471012616bc29a40938076024c0488543085a102421f850309e20fdc280850f03fe05d41db83950a820fc421484650a4e085428c8530842b10a4233865f0a4907fe0248047052210dc14b824f0a62149c20c84670a4a0fcc32f403b8a8a00ec32c8543085a10fc27f84c503fe15241af852b02ea0b5c11582150a620a3c37c42d7807609f437c41ff885a10fc27f850d0a02143c1fc843104fa0cdc0ff85270a2a1acc06a853c83ff14942988271032b05cc0d0856a82e70fcc38c403b8cb2151429a8543085a10fc281847109660204048820d03fe0e9428982d70a820e641f8803b032a0bcc3b6403b83fe0e940258047008a00ec0b983a70bf2189c32082f70e920bcc1fd863d0c5218ec051811701de00c433743a7876a103a1d2c04b0092190c31f83b50c650b5e0258045074a0e9c1ed841105ae0cd417f4659809601241cf876e86cf0f441b341c584e607120bbc04102ed19360f186788bf700fc34945ef82321c2a2f3c03f0bf5))) (q (ReplayFast.packedGroup 6 0x60a066c5390c2901c630381d90c12077c30781a704ca009c010801d002e08740f0861d004a17841f180710c320cf43b48355019901c630381d90c12078430e83e50c2a077c30781a704ca180412d81d30c160084038801d0e5a180c143861700f601dc05e839106ba14e41bf849e834f181c0e9860b003200840e7807103be183c00e809b03b218240f0861d004a17840d383e3040a0a6414d4071803a181c143861703b218240e9860b03be183c0f0861d00e2073c05e80190bc20cc430c82df05c20a8415b829d044e086c30182a3055e0f8c1c8824b04820e542ff42e183c218741958615065e184c16783310c32076430481df0c1e01ec05e825b04ca18041ae8539093e139c18142df83c2101430e428783c2187400c83250bad0a0e22d86468477073c1878019083608cc3568601017a0d24309823b0c2a0d7414084db09be125c27485390706096c22782a0847708cc11d860b04af0abc12b423b83ae0744320861c83fb049c16582330c1d07761ed861a809b113c3018117044e027403f860b03ea006402680ef01761834118860f0cc20a94143861b09960f0c23b8733074904fe0778117017a000c05f85f7027d070e0918477007e028c2fa860908e6002426b81df0c0e189c39c419d824603bc0c086390337028c0294181824600fc0518001000e000c01780e10c0a125434c873509c60ecc16f861307a218740bac31103c61a920a4c60f0232180c05a814882db0104304805d08e6135c30681498c1e04643018019057605220adc19102e904160fb80b10d51004600881270236183c30185430df50046051831b0086077402e807d09ae122432d847309c604140ad83b50c0e1cd43b08605044e00bc02a86430bfe00440ff415b80ba077418d804301461372082c04301461224271865881e7079c10581a907ee105c18682db0bc20ca409b86150d9a136c270869109ca13ac0ad83c702da18240ee850708da0ff40ce825b050603cc3078601020a0f5a0b6c1e703520ca430a86cd09b61a440ad81bb0861056e39c81850c12052c09cc1dd033504de1d981370c0e079c106820b04ee144c1fa83da826f0bf42f983b3061a028c0218019076a187419881eb0ca61ba4227860f026e1b5c04d860900c605442428600826f077c02385ff024608a430687670e86180c15180ef050e132c26686990c7e01f2096c6730a5904ae1a1861282270bbc30940a38146020a00cc01901d3184c053c2ef0c35025e02e805f0182182204ac0310c21006600c860701d217fc09b860f03be044c098860100b6039430b812b0c06029c09c861900820c3403e84e90d4a1a8c1c88097012a0e04170872f089e0ecc204861c81d3039430b80e90c060c340538129879a020a074c0e50c2e0c3400c86070bfa04a409685f30c02183c05184fa81cb0bdc30d40c187ca1852047c0a1010717f42f940198182020c2f985350031020e06080950bc2020c1e9861d0c1a08d40c483cf083d020e04780c10256180c04f81310c0204dc30780e501060254028847308f612d425f80e903060e4c0a581530c12181422381990d8e182a074c5350181023e0608095011e02242f0802f006218143088153030a060c21d823b01d20b4a060c5fd01810566298860e82670cfc1e481848183056430e85ff0be60f4c09980c082b31aac2fe8159026617fa0acc15302ae18240ac80e50106180c094812d0c0209bc307860d04ba103c097c6090c0a182c0e181ab0ad90306301812d0c1e04bc30c81290c0202540ad81830d56089c30e8689063a078c24980c105920284286415b8c0604b430781290c0203940ac81570c1209bc12e854c826717cc072809f01de04cc30e86ab02a6055c3028609005e0144239847b091612fc0ad860f088e19fa0adc11303f904ce2f980ef0d1604cc017816d0c0904ce07780e502b6027c089813300a2002439b413387a600f40728113013e056c364868d0c02078c099860e803302540c1808300310396041809506ce03940c081830033006432b4181830215ea1b3c1810bfe020c04a83670be6195c00c853503050d9e0c085ff012a0f4c30e860d0d4208d43b14181812a060411385fd0be603941e980ef0c3a180c3508129025e054c39980bf0c320d9c1d9861303fe0c6434f4181810602540c1801902a6060432b85f307a61a8430e41fd8d4e04cc05f41818bfa039608980950be6039439981850e72062430286a10c12089c0c985cd0c3a01740ee860b0bfe183435982310e060edc30b86030c66028c09480bf0bf5039630d85f3007a044c041809507660f0c1e483c70c3a184c18d80e50bfe04dc098812b0c1e180430181e300b6027c38484810c221a440c081830726052c3048199035207f4105860a8303023c04485e10302173411d80e905a61812072c61b078618741e48613063603942f98083012a060c0a986050326182c10686b38be618340c9860b05760abc1db860281cb184c1d98113044e1a7c07246ab812a189c0c246a18c0a064c33fc61b0cfe182a34fc49509c60b82349c4e909bd0f4e34983d30c051a4e30d80950bc203bc2ff860d0d26181c11a818903060f1c1a086688d271a2c07785ff0692184c04f8113007a04dc30781e30262180402d86a50d461cba1e9c12b07a617fa345c31b063a184c326c3430c31179e1a486128a1b) (q (ReplayFast.packedGroup 6 0x11ac03ec0a70c2601042ff80bd003a008400c809d0146026c30b8323063e186432e861480b3009404a8059011e1d64305405981e2025402c802500fa02da02cc0a70c260104012831b0c3a07d402c818a812b009404a81f3049314c40c14095808203c420e8025012a028c04786170c161ad40f382f90e06086c12485f30576027c30140958c1e186c1de83c3012a029c309861d04830c6c05bc0410bfe016c08e80bd00e211aa04ac0a70c26187418d80410bfe047402d803f00e202f40138025044e0254305808f03060e4c24080990c12125c12e80f506b602da0d3c1e903de182c304808f032214aa0b5c0410bfe007401080190de602e430786d50452181a097c40b0dd21872090c2650c11031e0638054822b06440ad80c7800a05e2062c4910a5902560f380250cdd021e03880bd004a11ac03ec227030d016610d85ec809f127416484b9093212ac0a88229033205e40fd86e2808301c405e85e101860314063860100b6021c08a804f0c3a07ac0fb81f103ea182c30786090c0e023c12e804100b2184c1a9861905c2185429c83150d050166043804f0c3a07d430381f10c1205440388017010a07ac30580590c360104061860103ee183c12e808f018a09bc08a805b018e02f401285e1025e025407a849d093612e403e8199063206a430c816b06aa1bba04ac017010e0214027861d03ea181c0f5860b00e2195c2f98041011e0454061860100b60d6c090847509020c4c18686150c2e056c32880948243021c027861d03ee030c0f886010c1e182412e81f5034d01660c886570be5013e08a80870186180402d80c7018a01c42f081210c1607940f386090c0e090402780590be6183430d824b078a184a125c6070082006418d84810146027c30b860305761a52027c2410952021c090860b03ce181c02080c30c0207a430781e50c1209740a880c504de045402d80710496120415b8613076a151c02c85f3009e154215bc0870242182c0f3860700820454061860100b601c4120824b0902028c175428785da186a120c0c30c02021c090860b03d2183c0f2860904ba079c0d3c60702a201c415b41218242181c30680c5018e009411a81cf030d048627e808f068a186418e812082fb102c1434121822a0104061860100b601c435286a3090e19cc1a48613076a047e3a08546822b030c050c60102420b32043c5e70142187408a8021003a0064043809b034e181c038809d0bfa10442f940a18482021c20485e10032030c06280c7023e183c050861504820ecc1e5817d0c2502861f083e50142109a0bec1150042007400c80870136027408f860f034e181c061860100e202f418982cd0082016c090817d00fa089c24d82a104b614e2120c021003a0064043809b013a047c30781a70c0e0104061860100b6031c06280710bc2113c22d845d084e186409083e10c2a0c541ae807d09d20e0a08ac61b0226008400e8019010e026c04e811f0c1e069c30380410186180402d8071048218741da84fd0636182c3968603022a18342438233055e13ac2d28283889e0ff2120c0870c36047c30780c7018a17841a382410c12102406280c70505090606180c5018e021c010801d0032026c2f081a70c0e186c1a382df013a047c30780410c02016c03881970142109c120845d0c32048424484e705de0f8430a424180321d6c119860c8143116c120875a810f021c08f860f0032028c30b82cb0be6028404f860b0c060ad434a42cb81460a1e17c861683931c143064087823e183c043860d04660b2a043c309010e047c30781a70c0e0104061860100b601c424386a5091219cc35184e70392187414383270c260ed417e80130a8e13f4305854304190bf618482e2850f030c300805b00e20c240d386070082122427381c9050d0b361a28618850f185430e830900b601c4020848909ce1a94351828706ba186419687310c250a1e1848303059e0b3430982e70c210726184832f06620cac309861905de185208fc1a70c0e0104061860100b601c408f828705320724184832f06620cac24486130c32185427382ef86ba1a6a0e4c287018e03142f081c9068e186a15bc691033d072614382b70532030c30081a70c0e031406382df008217841aa842707c6072215bc2870532030c300805b00e2047c0d386070082031406382df0912139c15b849b017a178430c82ef0c2a0d7429c825d0c120f8c2138303059e0d5c30942ef8c0201041f281c98392182216fc5e105be186418c83150c261854170c3e10a290b7e2f083530c260b7c1898614856f0a1c14c80c30c02047c0d386070082016c038807d056e1864170830d06a6184a170c0c5018e0a1c0618601023e016c03881a70c0e010414c807d0042007400c830901360adc30c84ad0bc2185c36280b30c1617cc0c882eb0c260c4c30a82df076611bc32042df88120f8422c8426856f0c3c18c82eb0c250a6600e802100320274051809b064a185a143c0c30c02069c303801d0042006430e8287013a028c04d861706420c8c18f86130c3218541ae83170d2613da143c61d0186180408f81a70c0e010402d807104961a9435183490e5e184a125c0c501860c7418d86190cca184a0d3c535034d073e2f08439084e05661de861a80e301c40e78159043617840f181db0c3a18241f183ea839f01c40e781a7804a) (ReplayFast.packedGroup 6 0x1834113860f08ba1b4415082b304b6007405f8601004301e43ae835b0d7a038a00ec45d0bc2098c09a86150626184c1a68351084e0f7428c401783ea07dc30387550c1d00362f080a70c26011430080c90196003418d83190626187430c861507c2109c22c8134801b011430080410bfe01c405e801d004200640068619004e005c30e80970662026c0128617015612dc05986030c1617cc07780a4804b00940278602804b029c30980250c0e008400e80170c3a003430c84370c1601bc2fe85f305ae0ecc02085ff00e200fc0138059012e1bb409186e90c1d01be00b861d004a181c0068619003a008402786030bfa10dc2f981910c15013e013800d0c3201640538613008204a42ff4017801a18640138059008a18040538613008217fc00b801d009e182c25b861700de180c1e686630be501be013800d0c32013c30580410bfe0094303805900e2029c30983b50129013e0538613004a181c1da800d0c32009c02c80410bfe01c400e802109fa013c08b86030bfa1c3c2f980a90c2d009e0128607014e184c02085ff00e2009c037807d0c3a0ed40bf860f03d207bc305860909fa102c23786170962138c18b827b0c2a1944308406f81320094303800d0c32029c30980410bfe02f403780a3011e185c305816b03d60794073861d0c12124c1da812c80fb009430380410bfe01c405e81f703e2183c304812304521b82013c0250c0e003430c80450c0201042ff8071017a0d8430a805f004e01f430e81f70c1e048c367407d808a1804006861906c218541ad80250c0e029c30983b50a11009e04c800d0c3201042ff80bd00de028c04786170c1605ac073848d09ca009a012c025008a180406580c9039d009e0228601014e184c1ad83610a0e1852012c02503ce182c04780410bfe07cc307812303da182402e8086804b011430080cb004e005c00e8021004a17840c1818502b2086202cc01d0042006404e80a301360c8c30b400d804a0164303808303e619bc02c8607010607cc02085ff024a029c30980450c02032c0648071017a00942f081ff092a138c03e846b00ba017c00686090c2a0b8c1d9818b07ce08fc213407d804a01f2041c0590c0e009404180c1011e182c0f3807d80fa03161d981848183183c06080a70c2602f402085ff010607fc24a84e30d3201643038125008a1804064803f00e2009423585f5001a182417181ed07661c6c0c540c1814e184c05e80410bfe020c0ff849509c61a6402c8607024a00fc03880c108d617d433c40c1808a180406585e1011e182c0f383a7076601f2041c0590c0e089c02080a706fa011430080cb004a0d640c34059808217fc02c8229018a183a02cc0590c16029c30980830c3a0ed406080410bfe049403880bd00fa18f423540c580b2182c11382570c19030602085ff017a07940f486090c1e08a406281fe816f0724307409582fe183c30682af0d71020e02c860b008217fc09280450c0201c405e801903d60a6404b846b0106089c11486030c1e0ad405a829b01f2051a041c0590c1607ac14c80410bfe049403880bd0cf611ac07780ed045217cc082860e80b3020c04780410bfe0494053861300e2064402783b50c3a025c02085ff00e2049430680bd0cf611ac077822704520bd4301404f8e2a0cdc1714045809e025430e80410bfe016c053861300e20074010801903d60a6402c809b008a02d405c85f30c06185c077830d0cf9016604a861d008217fc08e805b014e184c01f807106120cac244861509c608aa027c60b011e01042ff811d00e2016c01f811f09121344240869100b2181c05b860d0452183c113804f012a1874078841d004e005c00e8021003217840be86190182182407a80590c0e054402085ff012a187408e807100321784227845507060d7430a83df033e096c14d82ab0899030602085ff0bc20064078841d012a1874305804f016e089c02c86070452183c0be8619011e0474038805b007e047c24484d10902125c05e80cd089e0e0c1ae80c0819b006415083e504b603320bec021003a009c00b802508ba0e5c3b482a0823f01042ff80590c0e02dc114860f044e182c02780950c3a03c40538613004e005c00e802100320c6418986190c2a11741f280f5854208743ad40b78c16013c02c8607014e184c02085ff003a008400c80f50c1e02dc184830d052e026c05585f309e6180a05bc60b011e02da07ac04f011e016430380410bfe13ec0538613008217fc00e802100320c24186809b0c2e02cc05585f30eaa180a027c08f012a187402c8607008217fc08e80a70c2601c405e801903ee07c430786090452097402780b701ea0c641ad8619080e1aba04ac0590c0e01042ff811d014e184c03883b50636025408f860b011e05f412085f30452069c307411f812a029c30980590c0e0ed402085ff03ca14cc3044095814e184c02c8607076a01042ff80bd003a008400c8095023e0274051808f00fa026c30b860b04520c8c18f860f0c1a186430a82af0dce0e1208fc0a70c260c6c02c8607076a01042ff811d00b600fc0388487091219cc271824b0c1613f408f424b808217fc02c860704821834114860f014e184c18d811d00e2016c01f848709d602541da8019055e0a0c14f4241814e09043094095814e184c18d80590c0e0ed402085ff023a016c03880bd044e)))) (q (q (ReplayFast.packedGroup 6 0x9c30385fd0be600440c881d3061a023c34e83b30152187416d804300b2183c0fb8079010617fc38080630141020e09286e90c3101e6013860700ba0c342fe85f30022074c0c8808f00cf00f43764059804e181c0a8805d061a17f42f9801103a60644047803d0dda0c342fe85f30022009c30381d3032201640bc84b10d0e11cc0ad80070e0d016609180b6804f004401381f50c3a03942a04027804e01560728616804f186c008802700930f0c17840278266184c00881f9003215a40c28059004500463058011004e01243034027804e185c305801100960064041805506220c2c30e861503d6019c04d4055810e01e430481d900ba17f42f9860d004e185c051860b00aa00f435284ab0a5a089c12a40878c1a182c37a8148810701e4304815103b217f42f9860d004e185c051860b002200f404c8309065a0cbc30c861d010607f409285fe8107017424384b9010501e62fe85f300f2063c0484079804e185c051860b0022012c02a80190c1a021c36b807906120cb4193832f0c0a186430a861d029a017c33381e10ce6027c0b740878c1a009c30b80a30c16004402580550c3617f42f9803d0032182402e81d908de12ac3398095010e026c184832d090e186404fc1fd0a5e17fa043c067010e148a04ac60900ba028c2fe85f3007a07ac0f4861d0c1e05240ba408787760f041f74079810e182a013c60b0c360bb4008c61b05ee004430980550032185c03c8615004e182403286d70daa181c05380470bfe17f42f9809508da077c04f4095822e048c04a40278c2601542fe85f30c2e01e430a86cd09c219cc05980270c0e076429680a508da02de11383bf0bfd009e0cb80790022186c00c8417004e0fba059c0790c2a184c30b80b30d6e181a059c0550bfa17cc36684db0d2205440ec846d091e183430e8149027207a410340798c26185c18685fd0be6028c0088055007a01e40538609041a18340f4860f02920ee42fa40a780321d0c36b40798022006403386d50c0e184c02a80790c3a07ac04d80470bfe1904052c30d0bfa17cc051803d0c1a0abc3078149045217d4255852c80f30c342fe85f30146015401e800d0032078403c818f0c0a183415d82af0c06183c08c80870c1205b42fa86a309560b8c27a8007044e18ac029409f8a86183a03cc5fd0be6028c208402180de180a008c0990022082c18480990bfa17cc01e800d003206a4052844b041a06ec0e086090c0a01740a7818f0c0e183432a82af0c060444307809f023200840ed84870d6a12e42a2819900f1029604c820d0bc2029a008c0550c2617f42f985e101ca185c00886fd091e0cac30a86cd09c611f429e802f0c0a070405340118612184c2fe85f300aa039430b80a308d21c4404c85e10c3a151c30380a50c2a0ca430c80110c12118410680a785721832052c3090c2601542fe85f301ca185c051871108d218742a386070c360c040798332812b025430740978c56180a02ac055091e187404b80a50c0d015604b860700aa1bf430e80a5876a03a202ac61b0226025c30380e50c2e028c0d4861b0bfa17cc1da830d026e1874052860907ca06d430a8605031e00bc2768054814b186405185fd0be600f402e81d902a2150c30781270d01025e30d82fb0766186c39c8609012e187402486130bfa17cc00881370c31025e0f386fd041a09dc1f985128093079c0244095856a180a048c60b0c0a021e0f284828107082c0d4813880fb020c080407982021802027c30d0dc9010e309860703a6010c05183090816187419583310c2a186402f82cf0d0a003400c81250bfe17f42f9828109c2138c339847d009e031a02cc61d065618541988619059e017c02180a30612055c30481d10d0a0e8c092812704790126099861a80431834024860b03b60174039809f044e08d402c85ff0c2e1a5c05c80190612008436a404983b6065c02e80730c6a027c113803d003207e403c81930c1a186c30282350c76054c2ff807d00a60124006802d0062184416882e90c2a0c4c309407d854a11cc03e84c90107096c142407d801a0064239847909921294371851b0bee180203cc0730c6a089c305808f001a0064298860f054a01f403c860d046a08dc11685ff0b5e04fc39b407d8c1e182403186010b9e097428f407980e618d4113808f001a096c10b828509960b2423b84a70b5e090c2ff407381de15ea038c761016a180c05c861700df183402cc227046a08c42ff819d0c1d013e11380ea809b186c1e0861c808b0e641d8404181d60d041a5822e807f114c300402783ea0f0c011402583ce092200ec3f30399005e30185f301de007400b860b016e01cc03d80490c0e183404880810bc208a433a86050416070415e401d8042006400e81eb0d89008603386150c360c4c1768612802f005c00c80490096181c30984f30eaa0c4c113860f0c2a117409a82a1017e180412d8020803b180c2f9860b002e0c2400c809b003a181c012860f007e01341138603054a17cc00b8079061200642f0838f004e180435f849305921b8c30483e30a2e08b4306403f8c1e0a942f9801701de01cc03d87630c3618141e182010c8a157a013c5e1004d009630185f3003a181c00b85e108ba0094013c1350c2a0c4c30983d10a420612012c01908ba005c05f86010042096c29882a0803b005c00c84f30eaa) (q (ReplayFast.packedGroup 6 0x4404e85fd0be600f407780470c06135c158800a8063001430285fd0be600bc00980070bfe004404e805101de180c29e80aa800b004c00385ff002202042fe85f3001a013407786030156014c23980310c220014258867309c6015c02e805f0c1212f430a40578bfa17cc00880070bfe03bc30180ab013a14bc30c83430c261bac29e40058026004400385ff0bfa17cc02680ef0c0602ac0298473000a003c30682b104a205e2002c5fd0be6001429e4053801e17f42f980070bfe013430680ef0c060ac40098011013a00f42f086870016135c023811d024a05e433886010c32052c304820f037a09940df84570881002e02e805b00161824300875702f1013600780070bfe004404e85fd0be60134151805708f2014c2528603022e146c1ba814080af004c02a405385621832026c0390c16004c00780070bfe004404285fd0be600640208053023a049408b86010c32180c055805508e61a1c026861301521874368845d044e0a743388120809b004400385ff022e180c05581250c32003c205804d025d0156008809d0bfa015c2f940538072182c00385ff0bfa0b042f94041800e17fc008809d0bfa17cc02e805b00ea18243008757095d00e6009800f000e17fc008809d0bfa17cc05a8603022e12bc3068227055e009c02e805b0a49009e00385ff002202d43018117013a17f42f9803d0e9d004e00780070bfe004404e85fd0be600f40c8818f0c16186c302860d016a0abc30180ef022e009c26b84730026000c33d4027800e17fc00880b50c06045c2fe85f301de017402d8527004d004e008809d0bfa014c2f9400f800e17fc008809d0bfa17cc01e860f0246003c30580b50c0603bc0098607045219d430d80410c09004e007860b0026183c010c5fd0be613e4302802f0022001c2ff80b50c0603bc05c86170246027401e83930c1217d423b819a801f004c2fe85f3001e064c0c880590c0a054c303400f802202742fe85f3007a001c2ff860f0246008435284ab0d3200e4303822900e2003c2944039802617f42f98039005e1814024c153002202140c140398026001c2ff860f024617f42f9803d0022027401084d708e6021400680190d1a18ac301876300921812010c0130c1e001c2ff8011010a0204006805d00be000400586090c2a008430281550072184402c805508e61a1c03887630c0d01c6114817880b3004404285fd0be606440c1860680ab004404e85fd0be6003400c803100a202ac04b40218026001c2ff860f0bfa17cc0c980210c0e08a428e40218cee004e30780130042181a024c5490021008601080090002089c00385ff0246004404e85fd0be6012430580b50c0603bc39b80528093008402d860100ba18240048227000e17fc09180110bfa17cc0068019009202ac30180ef054a038435d8493020e0b2403e40498c36012439c4021844e001c2ff81230022027404285fd0be600f426b86a508e61284351869900b2008402a860b0c2200c40c9861b0c0a14fc39986130766013a02cc0070bfe048c008809d0bfa17cc01e800d0032185c05580b90c06182c12682a50bde18042fc851a80ab001c2ff81230bfa17cc01e8011013a135c239808100fe00342f083350042182c05d860d045a08dc02585490c09012e0a982d2804300442fe85f3016a0082009c227000e17fc3078123002202742fe85f3007a004c36986750322181430d860b0083009c26b85fb08e6000c02940278022001c2ff809d0bfa17cc02e80090c1203841d6865b0c2211e42ed40138bfa17cc00880070bfe03bc3018171048a183c04e800d003210f427d824f0c02085c080814504b1001e008809d0bfa17cc01e800d0032001c05a86030026136402580270c5601cc306860704660d2430786130232077c3924027804e0104303404b80220fec0034043836a0822013c535000e00442fe85f30082181c0388439004d01062f3801309b2004400380b50c0602e430b809d0bfa17cc186872f0502187430a83e50c120764146811b0599009e00984d90022001c04285fd0be6178403883b30a760d3c30983fb0d95004e00880070bfa17cc2f080130c0e01c421c83410cd21ad42d9801388e617f42f98013031e186c302860d001a00642f0804107560e7c0ee40138022001c05a86030172185c1a483450c261864186811b004e077c306823b0c1d001e2f380e5000e11cc26c860b0086181c0e985fd0be600440c88687001a185c05d830d05ba004c0bc8227099d001e006801901d6182c0218607044e0b340e985fd0be606440088319004e046c30180ab0a7a045400387070961009e008809d0bfa17cc01e80e5004e185a021c00d003214d407540278dda000429e40118086184c1a480430c260164013860900ca01e430b80430c26012c008801900aa026c0f882f080ab0044021861300f2185c19782f0804f015400880270c0e074c2fe85f3011e00f402e86a50bfa17cc00880270c0e064403c861708ee00c4308804305ce184a018c0310a79020e08b860280f3010c033c2870c25018e1a48059868617fc092861880ab010c30980550c320c3c1754055808604aa023c227001a006406f850a8087015416d8011004e181c0e985fd0be6064404780190152010c186861d0d3a0ecc02c860900ca07c404d80470bfe018c288806680c7048c041860e80b3) (ReplayFast.packedGroup 6 0x260068057001e00241b6829307e6008432f870d082a0062004c00f001a015c2328077040a002437c810f08660112007c011001a015c00b83f7080a0ffc203802904fa0a3c01d800f04aa0072007c03d00ce009c21f82230a02140c06784c708e2017c03a80f1001e097c2c14029880e09e423280770416051412a82c4802f00bc00686f905260a3c01c8255002e004400e8072802f0e7c00b82e500520c1201cc00d086a117a00ec01d07b600e4335818c80730f6c03c402f801a11940e340278422084c2bf400d80a60044006855d005e128c013402f8946163a006c02f00a6003401c804f06e2017201cc37306ee128c2c8402f80ae0024017400d80220162004c3f3038a0034010806100da002402580390846010c07c839c80bb16f413f858880af01740088564809f16ec13f858480130684004841300ae0cac027405d80f60172017c01100fa00bc03f407d8022008a017c07d005e1304033407f8aea166c2e4857c80fb16541b9858a80f7128c2ad4079803a13fa03bc27904aa0b0a011c0590946014a009c01306ee0dc42d1401180220bcc1d740058112019403f808b011a008c32b8061000a10ac15640698ab21634034857280eb15bc10f8570808b101c20280448027004c2d3407380e60dba00bc39f07fe005c172407386d60dcc2c3407186ee16fa037c06f06e20ddc2e1406f8b821712035c3730b7501361c6804c80bf09e402f403b851e00ea004c273001100de01b82d880cf15dc2bc406380c616441b9858480b3016403385d080a716ac2d64035806a16dc1bb85b8806b0dcc1b885b4806700cc01a8110805700ac029833a80bb01742c2837b0aad01761bc83770aa9010602e804080cf0ddc2ec406386e20ddc2c4405f828a042a02ec13d0d81016e1b4833106bd01661b983710b95015e139819480ab10042018044809f03dc027404d8716011201dc2910842013200cc03b0031014e01d839a80a300ec259404f8076080a026c03b0529012e01d828a809300ec389404780761b12022c03b013500ae01d802a807f09cc01f4009834215ac0044043874200ee01d809306e614da020c2750e9500fe1f981a1073a09ac20c8423042e04ec22686c302e500f6216842f0b0100e6004832b02e500c6154857d02c2058c2cf402f8ae20dcc2b7402d805a035406980d10b6100b62a9854b01ae153a013c3730b2d005e1cf80168017086c005402584f21772010c2790ba500760f981888033006404d838907f100661c3840508bd005e1ff83e907de0fcc327401386e61682008c3f10089003e0b284ef0a1e08841d4400d87e6068413981ca801709a406e828901861ce41274005800a188c30f81ab0c4100261f981a107d9001e13c82c6800b001431b81af0c5d00160d881ad0c59000e05681b90e51000600182270012181c00385ff0002004400284f90c0a18c432540058bfa00140058010800717f400280110006002e07280ba800700243038001000e17fc008800f0c1e000c30486310c0a054c0124003801e183c00486070006001c2ff85fd0be6001430180ef00220274006815700161804364802d005e18140da8166801f004405c86170012181c00180070bfe17f42f980050c0603bc000807b00ee02740f181810c3a014423981c30e8d002e229806b041d002630680070bfe17f42f980050c0603bc008809d00121814017800103be183c0e9860b055e07643048003001a08240db8253044e1b24300811108a5002600081df0c1e074c30582af03b2010c3044003800217f42f980030c0e074c0ef81d9031e182c30786090c0a1834157804280070014301800100f6004403f85fd0be60064001860f03aa1984305861700de0082001c00100f6000a002c001002202d430581d50c1e074430481d70c3a074c31486068003004400080050c26002c00480aa801700042fe800b002202ec00280668017000400880b90c2e00143098009861e1932002c0070bfe00442fe830d06360c6430b80ab0c3a005c30c4001801e00143038001000714c400385ff0022027404285fd0be6062433686050326182c30d80b9016a0f2430b8603079a184a000c0050c0e003c00385ff0bfa17cc00080ef0c1a180c11886da8003001c2ff80030106000c02a847309b212d400385ff023a180400780050c0e0004013860b001a002411c823f00c6184c00586050e3e18240ab8453041e098400e400b802202ac042808100fe00342f0815300961844062804e80130044001805508e612d400385ff023a180400780050c0e0004013860b013a02142fe85f3001a0064005860900121892005c453028a1c72004c14f05a9000e00780050c0e000400385ff002202742fe85f3007a1a34001802f0bf6181411380488003001c2ff8011013a02142fe85f3001a00642f0805d00b601d400080090c121804028815704ca114c239820f09160fcc070806b042a134a002c00f000e17fc008809d010a17f42f9800d0032004c0028605029a00c42398479096a1a1c2528179044e183400580390c160b54304804105460ac430181170a361a3c083805b007d01062fe85f300320014302814d00220274042800f002600c4239868702f2089c00584b50072182c16a860902f6001c2ff80410e3a05dc08e86008017001c2ff80050c0a0534009803108e61a1c0bc860d001e))) (q (q (ReplayFast.packedGroup 4 0x159c02986b102ba0044007400381f606840014007800e01c42de400786e201aa001c03f0849000613880dd034a0004001842907320fc4226843d085209c410b801504da09a4144800b001a093c21382bf0262005c28b864900660042001c003098a001a001c001098a006421483db02d217c400183d880330db4144827101ba069410b8001002a10f4127851706720f9c1a28364800300041b6400380320f542ea859c8003118c1cf843b01ba085c2628269051213c407f800107ca040c1b1840d084e05a402b802d01b2178c22880310031000619c826901fa10ec10b839f09e203740d1826d098a0a241388365081a109c224844502d20fa4218805501b2006c1638003008e015c01685e30bd217ac0008019060e164a00dc0d9016a01240578057005a178c2f285df0002064c03440198b320f542d44017885200aa002c15d0009005639c847f04cd003e0118062801b0a241234009800a05742e38052800f05a4002c00d0012118c006800906be00140f5805b00ae09e400383f3001e01440a1804900ca072a007c20506be07ac1b4810d0099001e0068009000a0d7c00881eb00ae0da413c820b028a02e405680b102220f6c00d803706860bfa002c00d00120d7c1ff800d0022015c004829108ca00941af800702860f6c02280150009) (ReplayFast.packedGroup 2 0x140428280110a1e13540ae82250d62033c02080068003159c0008009006a016400780108003000c0318001001a001c280850f08ce014a001c0030026159c00685010a1e002c0038053000a1ac2007c15d01b6014a005c5610012007c02c40038ac2004c1b68003000e00340058500801b110c2b3400b8a1e)) (q (ReplayFast.packedGroup 1 0x57c000800500690006001800100de018c0fd836d0ac2158c08482a70986001c13e84bb04ea03ec0d9826a800b0004037836d000615842e4800d00b2) (ReplayFast.packedGroup 0 0xc031856700a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14819 : (runProg 5 (evenMask 217) (s14819,get4 s14819 0) p14819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h84 h90 h100 h102 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u100 Z2270 100) 107) 108)
  have u112 := (R u108 (R u107 (R u100 Z2273 100) 107) 108)
  have u124 := (R u108 (R u107 (R u100 Z2276 100) 107) 108)
  have u76 := (R u108 (R u107 (R u100 Z2277 100) 107) 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s14819 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z1203,(R u117 Z2863 117),Z6885⟩,⟨(R u71 Z319 71),Z1566,Z3384,(R u71 Z319 71)⟩,⟨Z646,Z1871,Z3859,Z646⟩,⟨Z958,(R Z2426 u43 43),(R Z5097 u84 84),Z958⟩⟩,⟨⟨(R u65 Z28 65),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z2961 121),(R Z6980 u52 52)⟩,⟨(R u7 Z340 7),Z1605,Z3469,(R u7 Z340 7)⟩,⟨(R u7 Z720 7),(R u71 Z2010 71),(R (R Z4162 u84 84) u112 112),(R u7 Z720 7)⟩,⟨(R u117 Z1058 117),(R u121 (R u117 Z2550 117) 121),(R (R Z5258 u102 102) u106 106),(R u117 Z1058 117)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1386,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7717⟩,⟨(R u1 Z398 1),Z1653,Z3564,(R u1 Z398 1)⟩,⟨Z783,(R u108 (R u107 Z2219 107) 108),(R Z4650 u112 112),Z783⟩,⟨Z1115,Z2645,(R (R Z5598 u102 102) u106 106),Z1115⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1475,(R Z3259 u125 125),(R u71 (R u65 Z221 65) 71)⟩,⟨Z514,(R (R Z1790 u36 36) u43 43),Z3649,Z514⟩,⟨Z877,Z2336,(R (R Z5002 u102 102) u106 106),Z877⟩,⟨(R u7 Z1148 7),(R u117 Z2757 117),Z6030,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R (R Z1230 u84 84) u120 120),(R Z2876 u120 120),Z6889⟩,⟨(R u71 Z324 71),Z1580,Z3390,(R u71 Z324 71)⟩,⟨Z680,Z1977,Z3868,Z680⟩,⟨(R Z968 u84 84),Z2443,(R (R (R Z5141 u84 84) u102 102) u112 112),(R Z968 u84 84)⟩⟩,⟨⟨(R u65 Z33 65),Z1358,(R u126 (R u121 Z2996 121) 126),Z7437⟩,⟨(R u7 Z344 7),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3500,(R u7 Z344 7)⟩,⟨(R u71 Z733 71),(R u71 Z2018 71),(R (R Z4288 u90 90) u112 112),(R u71 Z733 71)⟩,⟨Z1076,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5301 u124 124),Z1076⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1390,(R u126 Z3204 126),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z430 65),Z1657,Z3606,(R u65 Z430 65)⟩,⟨(R (R Z809 u76 76) u112 112),(R u108 (R u107 Z2224 107) 108),(R Z4670 u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1126,Z2649,(R (R (R Z5710 u102 102) u106 106) u112 112),Z1126⟩⟩,⟨⟨Z267,(R Z1496 u125 125),Z3318,Z267⟩,⟨Z531,(R u100 Z1847 100),Z3754,Z531⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z2346 u110 110) u125 125),(R (R Z5019 u106 106) u124 124),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z1163 71),(R (R u117 Z2766 117) u125 125),Z6146,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u57 Z1239 57),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6893⟩,⟨(R u71 Z328 71),Z1586,Z3427,(R u71 Z328 71)⟩,⟨(R Z704 u110 110),(R u7 Z1987 7),(R Z3903 u84 84),(R Z704 u110 110)⟩,⟨Z976,Z2463,(R (R (R Z5150 u84 84) u106 106) u112 112),Z976⟩⟩,⟨⟨(R u1 Z39 1),Z1372,(R u57 Z3029 57),(R (R Z7529 u28 28) u52 52)⟩,⟨(R u71 Z366 71),Z1638,Z3506,(R u71 Z366 71)⟩,⟨(R u71 Z742 71),(R u71 Z2023 71),(R Z4394 u112 112),(R u71 Z742 71)⟩,⟨Z1088,Z2611,(R (R (R Z5380 u90 90) u106 106) u124 124),Z1088⟩⟩,⟨⟨Z162,(R (R (R Z1441 u76 76) u84 84) u90 90),Z3231,Z162⟩,⟨Z452,(R u65 Z1692 65),Z3613,Z452⟩,⟨(R u1 Z823 1),(R u107 Z2232 107),(R Z4821 u76 76),(R u1 Z823 1)⟩,⟨(R u7 Z1132 7),Z2658,(R (R Z5732 u102 102) u112 112),(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z305 7),(R u126 Z1530 126),Z3335,(R u7 Z305 7)⟩,⟨Z599,(R u100 Z1854 100),Z3780,Z599⟩,⟨Z917,(R u62 (R u46 Z2360 46) 62),(R (R Z5066 u84 84) u112 112),Z917⟩,⟨(R u71 Z1171 71),(R u126 (R u117 Z2803 117) 126),(R Z6394 u52 52),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1276 121),(R u121 Z2953 121),Z6898⟩,⟨(R u71 Z332 71),Z1595,Z3445,(R u71 Z332 71)⟩,⟨(R u7 Z713 7),(R u7 Z1995 7),(R Z4084 u106 106),(R u7 Z713 7)⟩,⟨Z1044,(R u121 (R u117 Z2538 117) 121),(R (R Z5181 u84 84) u124 124),Z1044⟩⟩,⟨⟨(R u65 Z71 65),Z1378,(R u121 (R u107 Z3058 107) 121),(R (R Z7695 u28 28) u52 52)⟩,⟨(R u71 Z370 71),Z1643,Z3524,(R u71 Z370 71)⟩,⟨(R u71 Z749 71),(R u121 (R u107 Z2121 107) 121),(R (R Z4516 u102 102) u106 106),(R u71 Z749 71)⟩,⟨Z1105,Z2640,(R (R Z5466 u106 106) u112 112),Z1105⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z3254,(R (R Z188 u76 76) u84 84)⟩,⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z1763 u102 102) u106 106),Z3642,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u65 Z851 65),(R u107 Z2241 107),(R (R Z4919 u84 84) u124 124),(R u65 Z851 65)⟩,⟨(R u7 Z1141 7),(R u100 Z2695 100),(R (R Z5768 u106 106) u112 112),(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z315 7),(R u126 Z1542 126),Z3355,(R u7 Z315 7)⟩,⟨Z631,(R u108 (R u100 Z1862 100) 108),Z3829,Z631⟩,⟨Z938,(R u62 (R u46 Z2367 46) 62),(R (R (R Z5081 u84 84) u90 90) u112 112),Z938⟩,⟨Z1182,(R u56 Z2830 56),Z6832,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1210,(R u117 Z2864 117),Z6886⟩,⟨(R u71 Z320 71),Z1569,Z3385,(R u71 Z320 71)⟩,⟨Z647,(R Z1897 u53 53),Z3862,Z647⟩,⟨(R Z964 u84 84),(R Z2427 u43 43),(R Z5109 u84 84),(R Z964 u84 84)⟩⟩,⟨⟨(R u65 Z29 65),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 Z2962 121),(R Z6990 u52 52)⟩,⟨(R u7 Z341 7),Z1606,Z3471,(R u7 Z341 7)⟩,⟨(R u7 Z722 7),(R u71 Z2012 71),(R Z4172 u84 84),(R u7 Z722 7)⟩,⟨(R u117 Z1064 117),(R u121 (R u117 Z2551 117) 121),(R (R Z5261 u102 102) u112 112),(R u117 Z1064 117)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1387,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7732 u52 52)⟩,⟨(R u65 Z424 65),Z1654,Z3568,(R u65 Z424 65)⟩,⟨Z787,(R u108 (R u107 Z2220 107) 108),(R Z4654 u112 112),Z787⟩,⟨Z1123,Z2646,(R (R Z5601 u102 102) u112 112),Z1123⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1485,(R Z3260 u125 125),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z515 u43 43),(R Z1791 u43 43),Z3651,(R Z515 u43 43)⟩,⟨Z879,Z2339,(R (R Z5005 u102 102) u112 112),Z879⟩,⟨(R u7 Z1149 7),(R u117 Z2758 117),Z6114,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z13 1),(R (R Z1231 u84 84) u120 120),(R u56 Z2888 56),Z6890⟩,⟨(R u71 Z325 71),Z1581,Z3422,(R u71 Z325 71)⟩,⟨(R Z701 u110 110),(R u7 Z1981 7),Z3875,(R Z701 u110 110)⟩,⟨Z969,(R u107 Z2444 107),(R (R Z5142 u84 84) u102 102),Z969⟩⟩,⟨⟨(R u65 Z34 65),(R Z1363 u28 28),(R u57 Z3019 57),(R Z7499 u52 52)⟩,⟨(R u71 Z362 71),Z1633,Z3501,(R u71 Z362 71)⟩,⟨(R u71 Z736 71),(R u71 Z2019 71),(R Z4342 u112 112),(R u71 Z736 71)⟩,⟨Z1077,Z2590,(R (R (R Z5363 u90 90) u102 102) u106 106),Z1077⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1391,(R u126 Z3208 126),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z431 65),(R u1 Z1663 1),Z3609,(R u65 Z431 65)⟩,⟨Z811,(R u108 (R u107 Z2225 107) 108),(R (R Z4749 u76 76) u124 124),Z811⟩,⟨Z1127,Z2651,(R (R Z5711 u102 102) u106 106),Z1127⟩⟩,⟨⟨Z287,(R Z1497 u125 125),Z3322,Z287⟩,⟨(R Z540 u76 76),(R u108 (R u100 Z1849 100) 108),Z3756,(R Z540 u76 76)⟩,⟨(R Z913 u84 84),(R u62 (R u46 Z2351 46) 62),(R Z5036 u112 112),(R Z913 u84 84)⟩,⟨(R u71 Z1165 71),(R (R u117 Z2767 117) u125 125),Z6150,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u57 Z1242 57),(R u57 Z2946 57),Z6894⟩,⟨(R u71 Z329 71),Z1588,Z3428,(R u71 Z329 71)⟩,⟨Z705,(R u7 Z1990 7),(R Z3947 u112 112),Z705⟩,⟨Z982,Z2507,(R (R Z5165 u84 84) u112 112),Z982⟩⟩,⟨⟨(R u65 Z67 65),Z1373,(R u121 Z3055 121),(R Z7586 u52 52)⟩,⟨(R u71 Z367 71),Z1639,Z3512,(R u71 Z367 71)⟩,⟨(R u71 Z745 71),Z2024,(R Z4396 u112 112),(R u71 Z745 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z2613,(R (R Z5406 u90 90) u124 124),(R (R Z1098 u30 30) u54 54)⟩⟩,⟨⟨(R Z163 u36 36),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z3233 u61 61) u64 64),(R Z163 u36 36)⟩,⟨Z453,(R u65 Z1694 65),Z3615,Z453⟩,⟨(R u65 Z840 65),(R u107 Z2233 107),(R (R (R Z4866 u76 76) u106 106) u124 124),(R u65 Z840 65)⟩,⟨(R u7 Z1135 7),Z2660,(R (R (R Z5736 u102 102) u112 112) u124 124),(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z306 7),(R u126 Z1535 126),Z3351,(R u7 Z306 7)⟩,⟨Z615,(R u108 (R u100 Z1858 100) 108),Z3789,Z615⟩,⟨Z924,(R u62 (R u46 Z2362 46) 62),(R (R Z5071 u84 84) u124 124),Z924⟩,⟨(R u71 Z1172 71),(R u126 (R u117 Z2807 117) 126),Z6713,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1277 121),(R u121 Z2955 121),(R Z6899 u52 52)⟩,⟨(R u71 Z333 71),Z1600,Z3446,(R u71 Z333 71)⟩,⟨(R u7 Z714 7),(R u7 Z1996 7),(R Z4124 u84 84),(R u7 Z714 7)⟩,⟨(R Z1046 u53 53),(R u121 Z2541 121),(R Z5182 u84 84),(R Z1046 u53 53)⟩⟩,⟨⟨Z88,Z1381,(R u121 Z3059 121),Z7705⟩,⟨Z386,Z1649,Z3531,Z386⟩,⟨(R u71 Z751 71),(R u121 (R u107 Z2123 107) 121),(R Z4560 u106 106),(R u71 Z751 71)⟩,⟨Z1106,Z2642,(R (R Z5532 u102 102) u106 106),Z1106⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1447,Z3255,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z1765,Z3644,(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u65 Z853 65),Z2295,(R (R Z4941 u90 90) u102 102),(R u65 Z853 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z316 7),(R u126 Z1546 126),Z3357,(R u7 Z316 7)⟩,⟨Z635,(R u100 Z1863 100),Z3830,Z635⟩,⟨Z940,(R u62 (R u46 Z2368 46) 62),(R (R (R Z5086 u84 84) u90 90) u124 124),Z940⟩,⟨Z1193,(R u56 Z2831 56),(R Z6837 u52 52),Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1222,(R u117 Z2865 117),Z6887⟩,⟨(R u71 Z321 71),Z1574,Z3386,(R u71 Z321 71)⟩,⟨Z651,(R Z1919 u102 102),Z3864,Z651⟩,⟨(R Z966 u84 84),(R u107 Z2439 107),(R (R (R Z5138 u84 84) u102 102) u106 106),(R Z966 u84 84)⟩⟩,⟨⟨(R u65 Z31 65),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z2963 121),Z7017⟩,⟨(R u7 Z342 7),Z1614,Z3472,(R u7 Z342 7)⟩,⟨(R u7 Z723 7),(R u71 Z2013 71),(R Z4226 u112 112),(R u7 Z723 7)⟩,⟨(R u117 Z1067 117),Z2560,(R (R Z5266 u102 102) u124 124),(R u117 Z1067 117)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1388,(R u126 Z3200 126),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z427 65),Z1655,Z3572,(R u65 Z427 65)⟩,⟨Z798,(R u108 (R u107 Z2222 107) 108),(R (R Z4666 u112 112) u124 124),Z798⟩,⟨Z1124,Z2647,(R (R Z5610 u106 106) u112 112),Z1124⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1487,(R u126 Z3294 126),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z518 u43 43),(R u107 (R u100 Z1799 100) 107),Z3663,(R Z518 u43 43)⟩,⟨Z882,(R (R Z2342 u110 110) u125 125),(R Z5006 u102 102),Z882⟩,⟨(R u71 Z1158 71),(R u117 Z2761 117),Z6126,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),(R (R Z1233 u84 84) u120 120),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6891 u28 28)⟩,⟨(R u71 Z326 71),Z1582,Z3424,(R u71 Z326 71)⟩,⟨(R Z702 u110 110),(R u7 Z1984 7),Z3880,(R Z702 u110 110)⟩,⟨Z971,(R u107 Z2446 107),(R (R (R Z5146 u84 84) u102 102) u124 124),Z971⟩⟩,⟨⟨Z35,Z1369,(R u57 Z3020 57),(R Z7510 u52 52)⟩,⟨(R u71 Z363 71),Z1635,Z3503,(R u71 Z363 71)⟩,⟨(R u71 Z739 71),(R u71 Z2021 71),(R Z4344 u112 112),(R u71 Z739 71)⟩,⟨Z1079,Z2602,(R (R (R Z5366 u90 90) u102 102) u112 112),Z1079⟩⟩,⟨⟨Z141,Z1392,(R u126 (R (R Z3210 u110 110) u125 125) 126),Z141⟩,⟨Z436,(R u1 Z1666 1),Z3610,Z436⟩,⟨(R u1 Z814 1),(R u107 Z2226 107),(R (R Z4754 u76 76) u84 84),(R u1 Z814 1)⟩,⟨Z1128,Z2656,(R (R (R Z5715 u102 102) u106 106) u124 124),Z1128⟩⟩,⟨⟨Z290,(R Z1498 u125 125),Z3326,Z290⟩,⟨Z547,(R u100 Z1850 100),Z3757,Z547⟩,⟨(R (R Z914 u84 84) u90 90),(R u62 (R u46 Z2354 46) 62),(R Z5059 u84 84),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z1167 71),(R (R u117 Z2770 117) u125 125),Z6158,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u57 Z1248 57),(R u121 Z2949 121),Z6895⟩,⟨(R u71 Z330 71),Z1589,Z3430,(R u71 Z330 71)⟩,⟨(R u7 Z707 7),(R u7 Z1992 7),(R (R Z4022 u76 76) u112 112),(R u7 Z707 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R u57 Z2509 57),(R (R Z5172 u84 84) u112 112),(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z69 65),Z1375,(R u121 (R u107 Z3056 107) 121),(R (R Z7595 u28 28) u52 52)⟩,⟨(R u71 Z368 71),Z1640,Z3517,(R u71 Z368 71)⟩,⟨(R u71 Z746 71),Z2030,(R Z4442 u112 112),(R u71 Z746 71)⟩,⟨Z1103,Z2632,(R (R Z5454 u102 102) u106 106),Z1103⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z3246,(R Z164 u36 36)⟩,⟨Z456,(R u65 Z1695 65),Z3619,Z456⟩,⟨(R u65 Z843 65),(R u107 Z2234 107),(R (R Z4910 u84 84) u102 102),(R u65 Z843 65)⟩,⟨(R u7 Z1137 7),Z2663,(R Z5742 u102 102),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z308 7),(R u126 Z1536 126),Z3352,(R u7 Z308 7)⟩,⟨Z625,(R u100 Z1860 100),Z3823,Z625⟩,⟨Z926,(R u62 (R u46 Z2364 46) 62),(R Z5072 u84 84),Z926⟩,⟨(R u71 Z1174 71),(R u126 Z2816 126),(R Z6804 u52 52),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1279 121),(R u121 Z2956 121),Z6900⟩,⟨Z334,Z1603,Z3447,Z334⟩,⟨(R u7 Z716 7),(R u7 Z1997 7),(R Z4131 u84 84),(R u7 Z716 7)⟩,⟨(R Z1047 u53 53),(R u121 Z2542 121),(R (R Z5206 u90 90) u124 124),(R Z1047 u53 53)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1384,(R u121 (R u107 Z3060 107) 121),Z7713⟩,⟨Z387,Z1650,Z3547,Z387⟩,⟨Z758,(R u121 (R u107 Z2125 107) 121),(R (R Z4562 u106 106) u112 112),Z758⟩,⟨Z1107,Z2643,(R (R Z5535 u102 102) u112 112),Z1107⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1461,Z3257,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z1787 u36 36) u43 43),Z3645,(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z864,Z2310,(R (R Z4945 u90 90) u112 112),Z864⟩,⟨(R u7 Z1145 7),(R u117 Z2746 117),(R Z5842 u112 112),(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z317 7),Z1553,Z3359,(R u7 Z317 7)⟩,⟨Z641,(R u108 (R u100 Z1864 100) 108),Z3854,Z641⟩,⟨Z942,Z2401,(R (R Z5087 u84 84) u90 90),Z942⟩,⟨(R u56 Z1195 56),(R Z2851 u53 53),(R (R Z6846 u28 28) u52 52),(R u56 Z1195 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1229 u84 84),(R u117 Z2866 117),Z6888⟩,⟨(R u71 Z322 71),Z1578,Z3388,(R u71 Z322 71)⟩,⟨Z652,Z1928,Z3866,Z652⟩,⟨(R Z967 u84 84),Z2441,(R (R Z5140 u84 84) u102 102),(R Z967 u84 84)⟩⟩,⟨⟨(R u65 Z32 65),Z1341,(R (R u121 Z2964 121) u125 125),Z7241⟩,⟨(R u7 Z343 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3498,(R u7 Z343 7)⟩,⟨(R u7 Z725 7),(R u71 Z2016 71),(R (R Z4286 u90 90) u112 112),(R u7 Z725 7)⟩,⟨Z1070,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5270 u106 106) u112 112),Z1070⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1389,(R u126 Z3203 126),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z428 65),Z1656,Z3591,(R u65 Z428 65)⟩,⟨(R Z805 u76 76),(R u108 (R u107 Z2223 107) 108),(R (R Z4668 u112 112) u124 124),(R Z805 u76 76)⟩,⟨Z1125,Z2648,(R (R Z5709 u102 102) u106 106),Z1125⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z1495 u125 125),(R (R (R Z3315 u112 112) u120 120) u124 124),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z519 u43 43),(R u108 (R u100 Z1846 100) 108),Z3670,(R Z519 u43 43)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z2344 u110 110) u125 125),(R (R Z5014 u106 106) u112 112),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z1161 71),(R u117 Z2764 117),Z6134,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R (R Z1234 u84 84) u120 120),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6892⟩,⟨(R u71 Z327 71),Z1583,Z3425,(R u71 Z327 71)⟩,⟨(R Z703 u110 110),(R u7 Z1986 7),Z3881,(R Z703 u110 110)⟩,⟨Z973,(R Z2451 u112 112),(R (R Z5147 u84 84) u102 102),Z973⟩⟩,⟨⟨(R u1 Z38 1),Z1370,(R u57 Z3022 57),(R Z7520 u52 52)⟩,⟨(R u71 Z365 71),Z1637,Z3505,(R u71 Z365 71)⟩,⟨(R u71 Z740 71),(R u71 Z2022 71),(R Z4384 u106 106),(R u71 Z740 71)⟩,⟨Z1082,Z2608,(R (R (R Z5375 u90 90) u106 106) u112 112),Z1082⟩⟩,⟨⟨Z158,Z1393,Z3211,Z158⟩,⟨Z440,(R u1 Z1672 1),Z3611,Z440⟩,⟨(R u1 Z817 1),(R u107 Z2230 107),(R (R (R Z4797 u76 76) u90 90) u124 124),(R u1 Z817 1)⟩,⟨Z1129,Z2657,(R (R Z5725 u102 102) u112 112),Z1129⟩⟩,⟨⟨(R u7 Z304 7),(R Z1499 u125 125),Z3328,(R u7 Z304 7)⟩,⟨Z551,(R u108 (R u100 Z1852 100) 108),Z3776,Z551⟩,⟨(R (R Z916 u84 84) u90 90),(R u62 (R u46 Z2356 46) 62),(R (R Z5062 u84 84) u102 102),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z1169 71),(R (R u117 Z2771 117) u125 125),Z6166,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1274 121),(R u121 Z2951 121),Z6896⟩,⟨(R u71 Z331 71),Z1592,Z3443,(R u71 Z331 71)⟩,⟨(R u7 Z710 7),(R u7 Z1993 7),(R Z4080 u102 102),(R u7 Z710 7)⟩,⟨Z1023,(R u121 Z2535 121),(R (R Z5177 u84 84) u112 112),Z1023⟩⟩,⟨⟨(R u65 Z70 65),Z1376,(R u121 Z3057 121),(R Z7641 u52 52)⟩,⟨(R u71 Z369 71),Z1642,Z3519,(R u71 Z369 71)⟩,⟨(R u71 Z748 71),(R u56 Z2044 56),(R (R Z4514 u102 102) u106 106),(R u71 Z748 71)⟩,⟨Z1104,(R Z2635 u52 52),(R (R Z5457 u102 102) u112 112),Z1104⟩⟩,⟨⟨(R Z166 u36 36),(R (R (R Z1445 u76 76) u84 84) u124 124),Z3247,(R Z166 u36 36)⟩,⟨Z459,Z1712,Z3620,Z459⟩,⟨(R u65 Z849 65),(R u107 Z2235 107),(R (R Z4911 u84 84) u106 106),(R u65 Z849 65)⟩,⟨(R u7 Z1139 7),Z2665,(R (R Z5761 u106 106) u112 112),(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z314 7),(R u126 Z1541 126),Z3353,(R u7 Z314 7)⟩,⟨Z628,(R u108 (R u100 Z1861 100) 108),Z3824,Z628⟩,⟨Z935,(R u62 (R u46 Z2365 46) 62),(R (R (R Z5077 u84 84) u90 90) u102 102),Z935⟩,⟨(R u71 Z1175 71),Z2825,(R Z6816 u52 52),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1280 121),(R u121 Z2957 121),(R Z6957 u52 52)⟩,⟨(R u7 Z339 7),Z1604,Z3449,(R u7 Z339 7)⟩,⟨(R u7 Z719 7),(R u71 Z2007 71),(R Z4136 u84 84),(R u7 Z719 7)⟩,⟨(R Z1049 u53 53),(R u121 (R u117 Z2544 117) 121),(R Z5207 u90 90),(R Z1049 u53 53)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1385,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7716 u52 52)⟩,⟨(R u1 Z389 1),Z1651,Z3550,(R u1 Z389 1)⟩,⟨Z779,(R u108 (R u107 Z2217 107) 108),(R (R Z4584 u106 106) u124 124),Z779⟩,⟨Z1109,Z2644,(R (R Z5544 u106 106) u112 112),Z1109⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1470 u30 30) u61 61),(R Z3258 u125 125),(R u7 (R u1 Z207 1) 7)⟩,⟨Z499,(R Z1788 u36 36),Z3647,Z499⟩,⟨Z875,Z2334,(R (R Z4950 u90 90) u124 124),Z875⟩,⟨(R u7 Z1146 7),(R u117 Z2748 117),Z5958,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z318 71),Z1554,Z3382,(R u71 Z318 71)⟩,⟨Z644,(R u100 Z1867 100),Z3858,Z644⟩,⟨Z943,(R Z2423 u43 43),(R Z5088 u84 84),Z943⟩,⟨(R u56 Z1200 56),(R u117 Z2862 117),Z6884,(R u56 Z1200 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p14819 ok14819)
