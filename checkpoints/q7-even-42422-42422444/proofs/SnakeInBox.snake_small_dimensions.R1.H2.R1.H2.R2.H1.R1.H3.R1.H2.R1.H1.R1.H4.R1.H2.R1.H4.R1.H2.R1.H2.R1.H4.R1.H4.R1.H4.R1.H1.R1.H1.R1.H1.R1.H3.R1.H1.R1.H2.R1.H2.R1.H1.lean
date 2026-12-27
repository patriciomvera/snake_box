import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s29750 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 954857684640038952) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 666607518621007880) (lf 57730333745161) (lf 57730333745161)) (lf 135805726941383)) (node (node (lf 79174032212100) (lf 589835) (lf 79174032212100) (lf 79174032212100)) (node (lf 792728653582860428) (lf 1144008871808237612) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131956429406352) (lf 6272559594774731063308) (lf 131956429406352) (lf 131956429406352)) (lf 132507192058031)) (node (node (lf 1204243) (lf 426024) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 1035944469373550644) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 828753600967917590) (lf 66526426882133) (lf 66526426882133)) (lf 136905708437720)) (node (node (lf 121506840682645) (lf 125358553464916) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115624272032) (lf 134702523547656) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202833862863) (lf 882796793409601574) (lf 140202833862863) (lf 140202833862863)) (lf 3244315))) (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (node (lf 25841275035683) (lf 131948911951912) (lf 25841275035683) (lf 25841275035683)) (node (lf 1679437) (lf 720650714149552136) (lf 1679437) (lf 1679437)) (lf 62129454243881)) (node (node (lf 81000834017446539126980612) (lf 100059182333963) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 918828887084433452) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 7969687071156861091852) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16175177905)) (node (node (lf 10182836931262867980292) (lf 136350985551916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136352328261814) (lf 9371981917422762115126) (lf 136352328261814) (lf 136352328261814)) (node (lf 123159866687700) (lf 7969714100451206758426) (lf 123159866687700) (lf 123159866687700)) (lf 140204310388927)) (node (node (lf 6375596055) (lf 139653278580836) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1103489671180615706) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 7969876242132420296752) (lf 53332690018337) (lf 53332690018337)) (lf 3195179))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 112155286896680) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832738445) (lf 7010555456314998652936) (lf 14832738445) (lf 14832738445)) (lf 16040878283)) (node (node (lf 1187979) (lf 1144014369970962486) (lf 1187979) (lf 1187979)) (node (lf 91882494582086001678942224) (lf 9371972904725949218860) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9002984002601856041108) (lf 7305793435686459179020) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1859763)) (node (node (lf 100615985488019) (lf 105565330604086) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 1026937269984591944) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 882793494874718240) (lf 120410684874907) (lf 120410684874907)) (lf 3547567)) (node (node (lf 53330676293661) (lf 864776894657495068) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026937276964839618) (lf 134704671424600) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876195) (lf 130854232637544) (lf 1876195) (lf 1876195)) (lf 3350935))) (node (node (node (lf 73735) (lf 85771235328007) (lf 73735) (lf 73735)) (node (lf 11745468587) (lf 1080990361923141672) (lf 11745468587) (lf 11745468587)) (node (lf 14966972619) (lf 882780300735184904) (lf 14966972619) (lf 14966972619)) (lf 15906676941)) (node (node (lf 1140957193) (lf 1117019160485757030) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 1026926274868150324) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 747678908983590932) (lf 122609976631495) (lf 122609976631495)) (lf 17114800375)) (node (node (lf 711654513434574986) (lf 117660629778496) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 140200551833759) (lf 1117024657037197384) (lf 140200551833759) (lf 140200551833759)) (node (lf 8265136760400524181660) (lf 891802893152731172) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3244303)) (node (node (lf 8265006124671624773776) (lf 981870486714007580) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127008023044291) (lf 5903588682303826657288) (lf 127008023044291) (lf 127008023044291)) (node (lf 1099008066820260036) (lf 972888577166475338) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195211)))) (node (node (node (node (lf 155655) (lf 3277151) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 1035922479140667432) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 7305586267904576503816) (lf 1663051) (lf 1663051)) (lf 1108016365720846534)) (node (node (lf 9664798852) (lf 14362402902) (lf 9664798852) (lf 9664798852)) (node (lf 1062946280693858444) (lf 864785690750566444) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 7231790286609372577804) (lf 6107603027) (lf 6107603027)) (lf 16040911055)) (node (node (lf 10134659219) (lf 589864) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 1080983764853276724) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 855785094336987158) (lf 53332287332425) (lf 53332287332425)) (lf 136905573990584)) (node (node (lf 990879889489084556) (lf 139652204838996) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4765294659) (lf 134699302060040) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099679) (lf 972868785957175334) (lf 122610245099679) (lf 122610245099679)) (lf 3211553))) (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 30239724199971) (lf 864791188308672552) (lf 30239724199971) (lf 30239724199971)) (node (lf 182524098150412) (lf 7305649318299359805448) (lf 182524098150412) (lf 182524098150412)) (lf 66528037642341)) (node (node (lf 112711552966797) (lf 126452897726504) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 1144008871808401452) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 7969714092754625363980) (lf 48933972254741) (lf 48933972254741)) (lf 974899)) (node (node (lf 85771907383428) (lf 589876) (lf 85771907383428) (lf 85771907383428)) (node (lf 4228341787) (lf 117653516124218) (lf 4228341787) (lf 4228341787)) (node (lf 1794139) (lf 7305649331493499338784) (lf 1794139) (lf 1794139)) (lf 140204243271870)) (node (node (lf 12819112095) (lf 864776894657396764) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 134702523777060) (lf 55530505183301) (lf 55530505183301)) (node (lf 193520556769312) (lf 972874283515314224) (lf 193520556769312) (lf 193520556769312)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 131948912115752) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 792708308187611144) (lf 1695823) (lf 1695823)) (lf 130857723248842)) (node (node (lf 1695889) (lf 1080976069815566412) (lf 1695889) (lf 1695889)) (node (lf 132504104607919) (lf 1008906378532012084) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232775720983) (lf 972854492306014220) (lf 52232775720983) (lf 52232775720983)) (lf 2007269)) (node (node (lf 963857191810515078) (lf 13690830906) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 69823350956079) (lf 1117010363385823304) (lf 69823350956079) (lf 69823350956079)) (node (lf 990912328639266970) (lf 6494001601647080685604) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227913)) (node (node (lf 10625756967207516225552) (lf 963856087936040988) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670172895966150788) (lf 1103490773510832196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007363) (lf 7969885260326791331908) (lf 15504007363) (lf 15504007363)) (lf 3342661))) (node (node (node (lf 1122439) (lf 10470121500) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 1144046255204073512) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 8191246156226359771144) (lf 16040845519) (lf 16040845519)) (lf 69826572574823)) (node (node (lf 3288473609) (lf 10469457948) (lf 3288473609) (lf 3288473609)) (node (lf 3557072917) (lf 116553870278708) (lf 3557072917) (lf 3557072917)) (node (lf 122609976533143) (lf 7305793440084505690132) (lf 122609976533143) (lf 122609976533143)) (lf 17114783975)) (node (node (lf 981871590588432522) (lf 14362001480) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1144019871287591070) (lf 9150611997831264501844) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825498701911) (lf 792724800862027814) (lf 69825498701911) (lf 69825498701911)) (lf 3178773)) (node (node (lf 2617548835) (lf 1144000075715264540) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575395639430) (lf 7305541231908302716936) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1099008066820014244) (lf 3391821)))) (node (node (node (node (lf 286739) (lf 3408225) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 105557411659816) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175256455500821782538) (lf 5903651732698609958920) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1108016365720617126)) (node (node (lf 614411) (lf 15436144742) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 1026915279751823404) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 8191020978444014092300) (lf 14698586323) (lf 14698586323)) (lf 140203773452463)) (node (node (lf 10403111059) (lf 16107044904) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 1144037459110920244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438565960) (lf 882787997316579350) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 16376496348)) (node (node (lf 2214846491) (lf 136353804124246) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 1103500665357533196) (lf 13624713411) (lf 13624713411)) (node (lf 140202699579551) (lf 891813892698193962) (lf 140202699579551) (lf 140202699579551)) (lf 3162407))) (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 131948912001064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980237) (lf 7010510420318724866056) (lf 13758980237) (lf 13758980237)) (lf 66527500738601)) (node (node (lf 7527046286980976582794) (lf 94567328596012) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 8486457131592242069548) (lf 16040452263) (lf 16040452263)) (node (lf 1531270608053633044) (lf 7305658327697637818380) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2023669)) (node (node (lf 954848892909928580) (lf 14630469684) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 483373) (lf 1144030862041055290) (lf 483373) (lf 483373)) (node (lf 1558297154224209946) (lf 747685506053357600) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3187075)) (node (node (lf 14966579355) (lf 1116978477548240924) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115941660810297348) (lf 134702523793446) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321377) (lf 891820490707484740) (lf 15101321377) (lf 15101321377)) (lf 3309873))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 1026932871938015272) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 972878683709308936) (lf 6375989319) (lf 6375989319)) (lf 130857051963562)) (node (node (lf 1302663) (lf 1008923973335646294) (lf 1302663) (lf 1302663)) (node (lf 132504104607889) (lf 4832313396) (lf 132504104607889) (lf 132504104607889)) (node (lf 65426780905495) (lf 7305604288900155785236) (lf 65426780905495) (lf 65426780905495)) (lf 8121147495)) (node (node (lf 1269787) (lf 15033172026) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 1144034160575987784) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832853197) (lf 765702103586127908) (lf 14832853197) (lf 14832853197)) (lf 3178765)) (node (node (lf 123708011454623) (lf 1116978477548339228) (lf 123708011454623) (lf 123708011454623)) (node (lf 47834058006599) (lf 134703328591940) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 972885278631592004) (lf 1876069) (lf 1876069)) (lf 3260743))) (node (node (node (lf 1122313) (lf 1105972) (lf 1122313) (lf 1122313)) (node (lf 3288702989) (lf 94562832252972) (lf 3288702989) (lf 3288702989)) (node (lf 16175079629) (lf 972852293282758664) (lf 16175079629) (lf 16175079629)) (lf 110621361578709332299202606)) (node (node (lf 11879456909) (lf 117658213859356) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 954875276826345524) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8191327264458147414166) (lf 8191246162823429537812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577781943)) (node (node (lf 15944730714125) (lf 15435874376) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 8855473108646722584676) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658228184424395685918) (lf 909828290939273254) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162391)) (node (node (lf 11476967587) (lf 9150539909450900865052) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 5682263782215928414216) (lf 57729259987013) (lf 57729259987013)) (lf 57731273252903) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 119852807651368) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893198019) (lf 828750301493461000) (lf 13893198019) (lf 13893198019)) (lf 57731273498697)) (node (node (lf 1663115) (lf 954848891969896476) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 8043645201829859950636) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 7305586270103599759372) (lf 14430134467) (lf 14430134467)) (lf 202317723713640)) (node (node (lf 14161240211) (lf 11543314476) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1144039658134208564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 972859989864153110) (lf 136903762043093) (lf 136903762043093)) (lf 1720444884563640414)) (node (node (lf 2080595991) (lf 126458870415456) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1103490770289606676) (lf 14161600707) (lf 14161600707)) (node (lf 9371954918371161129118) (lf 972878686393663536) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3309863))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 981890277923356712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871693) (lf 747672311913824264) (lf 130305886871693) (lf 130305886871693)) (lf 62129453998121)) (node (node (lf 253963) (lf 126450682724363) (lf 253963) (lf 253963)) (node (lf 62125695672361) (lf 8412724198492798189612) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307415701) (lf 792710507210866700) (lf 119311307415701) (lf 119311307415701)) (lf 2023651)) (node (node (lf 10256777031044682629126) (lf 16107044916) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 532509) (lf 1026926274868215872) (lf 532509) (lf 532509)) (node (lf 121510733373595) (lf 972878685319921696) (lf 121510733373595) (lf 121510733373595)) (lf 3260675)) (node (node (lf 8191210140627843104918) (lf 7822194192156302082076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 1103489672657010736) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714764448) (lf 972888582535184458) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522871))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 1035953265466703912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695943) (lf 855758702970912776) (lf 1695943) (lf 1695943)) (lf 1941677)) (node (node (lf 1695903) (lf 1026943869403299936) (lf 1695903) (lf 1695903)) (node (lf 8855301943827497320592) (lf 125351036928052) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610110881991) (lf 7305631310497920057364) (lf 122610110881991) (lf 122610110881991)) (lf 8523800663)) (node (node (lf 85232590831888008332066826) (lf 16643981370) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117047) (lf 1080989262411497544) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101304989) (lf 882806693040783396) (lf 15101304989) (lf 15101304989)) (lf 3293453)) (node (node (lf 123708011454609) (lf 9371765730346996776988) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217785703672605851654) (lf 134704670769240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603336999258325028) (lf 909835983359918150) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408201))) (node (node (node (lf 79791760605864921497911300) (lf 1105978) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 1026915279751774252) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429406412) (lf 5682263784414951669772) (lf 131956429406412) (lf 131956429406412)) (lf 16175194319)) (node (node (lf 1187977) (lf 131951865233436) (lf 1187977) (lf 1187977)) (node (lf 105015777091751) (lf 1080976068271767604) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 999880488116797460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 206716307161192)) (node (node (lf 88521223397525) (lf 136353133035596) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389089) (lf 9372026978707803340900) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862875) (lf 1071957877524906022) (lf 140202833862875) (lf 140202833862875)) (lf 3293463)) (node (node (lf 12013854883) (lf 94561892663336) (lf 12013854883) (lf 12013854883)) (node (lf 57729259986953) (lf 7231790284410349322248) (lf 57729259986953) (lf 57729259986953)) (lf 108203214755541699262988326) (lf 3490135))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 155653) (lf 155653)) (node (lf 29139809902627) (lf 981879282806915112) (lf 29139809902627) (lf 29139809902627)) (node (lf 12101532535098123534404) (lf 6124994647185017716744) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 135805726941351)) (node (node (lf 79174032212100) (lf 13691314252) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693907620) (lf 819749694074175532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131956429389968) (lf 6493920523659648335884) (lf 131956429389968) (lf 131956429389968)) (lf 140203907735759)) (node (node (lf 1543675923) (lf 12214255656) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 1080980466318344244) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348809) (lf 7305658333195195957270) (lf 53332287348809) (lf 53332287348809)) (lf 136905708437688)) (node (node (lf 121506840682637) (lf 126458065109076) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115624206496) (lf 1103489669972656136) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202833862815) (lf 7969885243834116915238) (lf 140202833862815) (lf 140202833862815)) (lf 3277083))) (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 136347495333928) (lf 30239321546787) (lf 30239321546787)) (node (lf 42336231399437) (lf 6125057697579801018376) (lf 42336231399437) (lf 42336231399437)) (lf 66527500755017)) (node (node (lf 81000834017453136398098442) (lf 9328607272) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879702695) (lf 954857684640268332) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 828750301761896460) (lf 1744981) (lf 1744981)) (lf 132507124990128)) (node (node (lf 10182981046450943836164) (lf 12214255668) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16644513974) (lf 1080969471201902650) (lf 16644513974) (lf 16644513974)) (node (lf 136354006221012) (lf 828753601236353050) (lf 136354006221012) (lf 136354006221012)) (lf 140204310257855)) (node (node (lf 6375858207) (lf 774704900767809564) (lf 6375858207) (lf 6375858207)) (node (lf 42336097181763) (lf 1103490770692259866) (lf 42336097181763) (lf 42336097181763)) (node (lf 193520556818520) (lf 882802290967740464) (lf 193520556818520) (lf 193520556818520)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 116553870278696) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906480269) (lf 7231916385199915925512) (lf 15906480269) (lf 15906480269)) (lf 16040878251)) (node (node (lf 1187975) (lf 126450682773515) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491159056) (lf 9371981911925203976236) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9003002017000365523092) (lf 882782499758440460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1728691)) (node (node (lf 118209782145171) (lf 139650191573046) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356244535) (lf 1117009263874179144) (lf 35738356244535) (lf 35738356244535)) (node (lf 999920078253867210) (lf 7453376406470775062560) (lf 999920078253867210) (lf 999920078253867210)) (lf 3383707)) (node (node (lf 10625612834976808796176) (lf 85766739230748) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 954875284410613892) (lf 16443179112) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15369789635) (lf 7305793463174249873470) (lf 15369789635) (lf 15369789635)) (lf 3522881))) (node (node (node (lf 188423) (lf 85770966892555) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 1117019159478976552) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 8781532959386884407304) (lf 16040714443) (lf 16040714443)) (lf 15906676909)) (node (node (lf 2214731789) (lf 10469310492) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 1080969471201902644) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631447) (lf 792714905257377812) (lf 122609976631447) (lf 122609976631447)) (lf 16712130791)) (node (node (lf 8043492070650799079562) (lf 136352327729216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864796144030826654) (lf 8043744303011894837332) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826911) (lf 828755801064947750) (lf 1826911) (lf 1826911)) (lf 3260687)) (node (node (lf 1008911880453079184) (lf 1026906483658801180) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127008023109831) (lf 6124949611188743929864) (lf 127008023109831) (lf 127008023109831)) (node (lf 1099008066820260004) (lf 999917871512141912) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244363)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 1080958476085461032) (lf 55528894341157) (lf 55528894341157)) (node (lf 50033081294923) (lf 7969669054559328321544) (lf 50033081294923) (lf 50033081294923)) (lf 1108016365720846502)) (node (node (lf 106507) (lf 14630871130) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 94562832302124) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 7305577262904345001996) (lf 5704933395) (lf 5704933395)) (lf 17114718415)) (node (node (lf 10403094675) (lf 15033172008) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 1026943867054456884) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769429) (lf 972878684648833046) (lf 66526963769429) (lf 66526963769429)) (lf 2007277)) (node (node (lf 990878240020267148) (lf 119861129461846) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033730115) (lf 1103463281961631756) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612367) (lf 828759099868315690) (lf 140202699612367) (lf 140202699612367)) (lf 3244321))) (node (node (node (lf 1335435) (lf 3260783) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 1144014369366392872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980293) (lf 738665112659066888) (lf 13758980293) (lf 13758980293)) (lf 62129454227529)) (node (node (lf 6346382602072256233604) (lf 136348502523944) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 7822338316140471222316) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522516036) (lf 738667311682322444) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 811091)) (node (node (lf 954848892909928580) (lf 13690830900) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 123151745351738) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 6494001599448057430048) (lf 52232909840411) (lf 52232909840411)) (lf 140204243140798)) (node (node (lf 14966595743) (lf 1026906483658653724) (lf 14966595743) (lf 14966595743)) (node (lf 55531042054213) (lf 1103489671851704356) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321437) (lf 891817192172601406) (lf 15101321437) (lf 15101321437)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 136347495497768) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 882806691161735176) (lf 5302214727) (lf 5302214727)) (lf 130857723248810)) (node (node (lf 1302667) (lf 963886877550231636) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 1035927976698888244) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106488855) (lf 7305586274501646270484) (lf 48934106488855) (lf 48934106488855)) (lf 2007253)) (node (node (lf 963870385950048390) (lf 14227767354) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 69823350956063) (lf 1144031961552699464) (lf 69823350956063) (lf 69823350956063)) (node (lf 999919527894007962) (lf 828753601907441700) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260681)) (node (node (lf 10625756967207516209168) (lf 1008892084880834588) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1026937276964839556) (lf 1103492972534120516) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15504007331) (lf 8191246189211708604484) (lf 15504007331) (lf 15504007331)) (lf 3162439))) (node (node (node (lf 1237127) (lf 1105960) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 819749693805723692) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101190349) (lf 891787499989942280) (lf 15101190349) (lf 15101190349)) (lf 13503584177088541540398)) (node (node (lf 3288604689) (lf 105563585773596) (lf 3288604689) (lf 3288604689)) (node (lf 1387137825643986964) (lf 117653516124212) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804653068439) (lf 7969876226739257507860) (lf 135804653068439) (lf 135804653068439)) (lf 17114783959)) (node (node (lf 1286173) (lf 14630469704) (lf 1286173) (lf 1286173)) (node (lf 9371810785588483047582) (lf 9371981933915436531796) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69825364451415) (lf 855785095410728998) (lf 69825364451415) (lf 69825364451415)) (lf 3195157)) (node (node (lf 2885984291) (lf 9150449837458353291292) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442438) (lf 7969624018563054534664) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1892455) (lf 3490125)))) (node (node (node (node (lf 548883) (lf 3440993) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 4832264232) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175256455500754599946) (lf 7305604282303086018568) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 9076870067985174806694)) (node (node (lf 1155211) (lf 16107233392) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 1035922479140782124) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 666609717644263436) (lf 14295916739) (lf 14295916739)) (lf 9372026984762097385646)) (node (node (lf 12013723795) (lf 16643981352) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1035953265466703924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900403601495457864) (lf 7969885235038023893014) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 2089087)) (node (node (lf 2214846487) (lf 139652339056726) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 134699570495500) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918371161194702) (lf 101166479114282) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3211559))) (node (node (node (lf 1597603) (lf 3375473) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 139646432919592) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849541) (lf 7231871349203642138632) (lf 121509793849541) (lf 121509793849541)) (lf 57731139051561)) (node (node (lf 253969) (lf 1026915282100977708) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 8855392013067104190508) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 747674510937079820) (lf 117112149942421) (lf 117112149942421)) (lf 2007267)) (node (node (lf 116558702747780) (lf 15033172020) (lf 116558702747780) (lf 116558702747780)) (node (lf 483357) (lf 1144037459110920250) (lf 483357) (lf 483357)) (node (lf 1558295504352788506) (lf 7305676353091263610912) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195139)) (node (node (lf 12819095703) (lf 774704901304713244) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 1103490771497566246) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101305049) (lf 107764488405060) (lf 15101305049) (lf 15101305049)) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331929636) (lf 1026937269984591912) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449731143) (lf 999900281473581064) (lf 7449731143) (lf 7449731143)) (lf 1974509)) (node (node (lf 1433735) (lf 1035945571099918422) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 112155286782004) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151174) (lf 7969687075554907602964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121147479)) (node (node (lf 50031738724379) (lf 15301640250) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251522628260181950494) (lf 1117015860944044104) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832853149) (lf 828759099465662500) (lf 14832853149) (lf 14832853149)) (lf 3195149)) (node (node (lf 106113677893777) (lf 1144000075715215388) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630151028807) (lf 1103512763743715396) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731139018789) (lf 999906876395864132) (lf 57731139018789) (lf 57731139018789)) (lf 3293511))) (node (node (node (lf 40134926016521) (lf 1138740) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390292645) (lf 918828887084269612) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101173905) (lf 999873891047030792) (lf 15101173905) (lf 15101173905)) (lf 13503584176538181550126)) (node (node (lf 1187981) (lf 119857237147676) (lf 1187981) (lf 1187981)) (node (lf 105015777091763) (lf 963882476215304244) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002144061571222) (lf 891794097059708948) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577650871)) (node (node (lf 18143888187405) (lf 16107044936) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362477601) (lf 9150621013826612281444) (lf 4362477601) (lf 4362477601)) (node (lf 105785658223678075989245982) (lf 972878685722574886) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211543)) (node (node (lf 12013838499) (lf 8486511165991677591580) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 5903624711100845686792) (lf 40136939708425) (lf 40136939708425)) (lf 61029808136231) (lf 3473749)))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 123151745187880) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698537163) (lf 7231844327605877866504) (lf 14698537163) (lf 14698537163)) (lf 57731273498665)) (node (node (lf 1155085) (lf 981870489734168604) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 8412580083304722071596) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 828747003226963980) (lf 14430134419) (lf 14430134419)) (lf 1657386792662138928)) (node (node (lf 7748434236364146507923) (lf 116559775957036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 1144040757645852724) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930391) (lf 828750302701420570) (lf 136904298930391) (lf 136904298930391)) (lf 1720444884563640382)) (node (node (lf 4228112411) (lf 136354475212896) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 1103489670912180246) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918370892693662) (lf 101166881767472) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3326247))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652230) (lf 1026926274868150312) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832738501) (lf 828755799051681800) (lf 14832738501) (lf 14832738501)) (lf 66527500509225)) (node (node (lf 647199) (lf 100064618299446) (lf 647199) (lf 647199)) (node (lf 62126769446957) (lf 9371954890327439704108) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510330671253) (lf 882806691430170636) (lf 121510330671253) (lf 121510330671253)) (lf 2023635)) (node (node (lf 10256777044238822162438) (lf 16643981364) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 434221) (lf 1080969471201968192) (lf 434221) (lf 434221)) (node (lf 122610245066955) (lf 999900283084193824) (lf 122610245066955) (lf 122610245066955)) (lf 3318163)) (node (node (lf 1318945) (lf 8412490002516081475612) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 1103490772168654896) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 111063023288394) (lf 1859683) (lf 1859683)) (lf 3244351))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 1080989262411497512) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1827023) (lf 7305793433487435923464) (lf 1827023) (lf 1827023)) (lf 16175177957)) (node (node (lf 1695919) (lf 1035951068658057312) (lf 1695919) (lf 1695919)) (node (lf 1080969475564880016) (lf 131948912001076) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122610110881943) (lf 7969714097152671875092) (lf 122610110881943) (lf 122610110881943)) (lf 8523800631)) (node (node (lf 85232590957989897410068490) (lf 17046683706) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117039) (lf 1117018059967332424) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832804045) (lf 891813892295540772) (lf 14832804045) (lf 14832804045)) (lf 3326221)) (node (node (lf 864779649745649808) (lf 864776894657544220) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217821732469624815622) (lf 1103512765085892696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1603338648727093284) (lf 8191327255104513048646) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3457353))) (node (node (node (lf 9740205152082650513412) (lf 1138746) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304007577765) (lf 1035922479140732972) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159128408208) (lf 5903624713299868942348) (lf 123159128408208) (lf 123159128408208)) (lf 16175194287)) (node (node (lf 11879587985) (lf 136349911810076) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 1144026463994478644) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 828750302432985110) (lf 1777753) (lf 1777753)) (lf 206716307161176)) (node (node (lf 88521223397517) (lf 117661971955796) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 9150666050922397696102) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195679) (lf 855775195645329446) (lf 123710025195679) (lf 123710025195679)) (lf 3326231)) (node (node (lf 15235080355) (lf 864785690750451752) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745221) (lf 7305577260705321746440) (lf 57730333745221) (lf 57730333745221)) (lf 131407143526599) (lf 3178841))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 1008900880973791272) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101460469257547055112) (lf 828744803935240200) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 131407143297191)) (node (node (lf 9195012228) (lf 14228185172) (lf 9195012228) (lf 9195012228)) (node (lf 1062946280693907596) (lf 8412535047308448284716) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 828743704692031500) (lf 1728595) (lf 1728595)) (lf 140203907735727)) (node (node (lf 1812111379) (lf 475176) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 1144030862041055284) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769431) (lf 747680008495218710) (lf 66526963769431) (lf 66526963769431)) (lf 1121531563521802424)) (node (node (lf 720662262378037388) (lf 131955623329876) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115221553312) (lf 1103490769484300296) (lf 106115221553312) (lf 106115221553312)) (node (lf 122610245099727) (lf 891803992664358950) (lf 122610245099727) (lf 122610245099727)) (lf 3293467))) (node (node (node (lf 1335431) (lf 3359079) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 139646432870440) (lf 30239724216359) (lf 30239724216359)) (node (lf 182524098199620) (lf 6493992579054663139336) (lf 182524098199620) (lf 182524098199620)) (lf 66527500754985)) (node (node (lf 95118293082253) (lf 105562176487464) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 1008900880974020652) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369429) (lf 7010483400919983849484) (lf 48933972369429) (lf 48933972369429)) (lf 974947)) (node (node (lf 117108525670547) (lf 475188) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 1116998268757737530) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354476007638) (lf 7305793443383040573466) (lf 136354476007638) (lf 136354476007638)) (lf 140203773386943)) (node (node (lf 10805829787) (lf 85765396955164) (lf 10805829787) (lf 10805829787)) (node (lf 46734143692867) (lf 1103489671583268896) (lf 46734143692867) (lf 46734143692867)) (node (lf 193520556818464) (lf 7969885249331675054128) (lf 193520556818464) (lf 193520556818464)) (lf 3309867))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 125351037042728) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793800333) (lf 7305703361494888349704) (lf 121509793800333) (lf 121509793800333)) (lf 16040681643)) (node (node (lf 1302673) (lf 116553870278663) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 100059450884148) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 7969885229540465754124) (lf 1761367) (lf 1761367)) (lf 1108019663920054450)) (node (node (lf 118209782210711) (lf 12885426234) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823350956091) (lf 981902372551442504) (lf 69823350956091) (lf 69823350956091)) (node (lf 999920078253867162) (lf 891800694129475616) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178761)) (node (node (lf 10625756950164884652048) (lf 918820090991247388) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1026932878448541828) (lf 1103489673596534846) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15369789603) (lf 7969885257028256448574) (lf 15369789603) (lf 15369789603)) (lf 3547567))) (node (node (node (lf 319495) (lf 112159246352395) (lf 319495) (lf 319495)) (node (lf 783720904639398026) (lf 1144040757645852712) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 7453376393276635529224) (lf 14966972615) (lf 14966972615)) (lf 15906480301)) (node (node (lf 3288473613) (lf 94568469331996) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 1116998268757737524) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 972878684514615316) (lf 118211661586583) (lf 118211661586583)) (lf 16712130775)) (node (node (lf 981871590655615114) (lf 139650862661696) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1144019871287656622) (lf 8265105231896812109908) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 53332690034775) (lf 828759099599880230) (lf 53332690034775) (lf 53332690034775)) (lf 3293455)) (node (node (lf 1008911880453062800) (lf 1035913683047759900) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 963883583311200390) (lf 6493884492663606050824) (lf 963883583311200390) (lf 963883583311200390)) (lf 1099004218327990436) (lf 3293515)))) (node (node (node (node (lf 286731) (lf 3342687) (lf 286731) (lf 286731)) (node (lf 88255274378863047984037892) (lf 1144008871808172072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99739700883462732043010058) (lf 8191029983444245594120) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1071983720075411622)) (node (node (lf 221195) (lf 15033491552) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 918828887084318764) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 7453151215494289850380) (lf 6107619411) (lf 6107619411)) (lf 17114718383)) (node (node (lf 12013707411) (lf 15301640232) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 1035951066443415604) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865737) (lf 101165136936982) (lf 66526426865737) (lf 66526426865737)) (lf 2007261)) (node (node (lf 990879889489035404) (lf 123159664394326) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033746499) (lf 1103489670241091596) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612319) (lf 792726999885283370) (lf 140202699612319) (lf 140202699612319)) (lf 3277089))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 105557411708968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832738507) (lf 6494001586253917896712) (lf 14832738507) (lf 14832738507)) (lf 62129454227497)) (node (node (lf 7526974222789667537028) (lf 139646432772107) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 9371864818334892130348) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522515988) (lf 6494001588452941152268) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 811059)) (node (node (lf 116558702747794) (lf 14227767348) (lf 116558702747794) (lf 116558702747794)) (node (lf 532539) (lf 1144026463994478650) (lf 532539) (lf 532539)) (node (lf 1558297154224275530) (lf 828753601639006240) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 140203706269886)) (node (node (lf 10671579287) (lf 1035913683047612444) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 1103490771363348516) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321433) (lf 999903583229689918) (lf 15101321433) (lf 15101321433)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 139646433034280) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989323) (lf 891813890416492552) (lf 6375989323) (lf 6375989323)) (lf 130857723052202)) (node (node (lf 1433739) (lf 1008922873824018516) (lf 1433739) (lf 1433739)) (node (lf 132504104607917) (lf 1080963973643681844) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 828747003763834900) (lf 52232641372183) (lf 52232641372183)) (lf 2023543)) (node (node (lf 963870386419851398) (lf 14362001466) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 69823216705591) (lf 1008926169741606984) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305051) (lf 747687705076613156) (lf 15101305051) (lf 15101305051)) (lf 3293449)) (node (node (lf 106113677910173) (lf 1026906483658752028) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 1103500669115629636) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 891820485338775620) (lf 1859779) (lf 1859779)) (lf 3211591))) (node (node (node (lf 1368199) (lf 11543830572) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 94561892728876) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174932173) (lf 7969903241739952013320) (lf 16174932173) (lf 16174932173)) (lf 13503521126143398363182)) (node (node (lf 9731940489) (lf 10469572636) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 126450682888244) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 882786897804951572) (lf 135804116066455) (lf 135804116066455)) (lf 17114783927)) (node (node (lf 18143888236565) (lf 15033172040) (lf 18143888236565) (lf 18143888236565)) (node (lf 1144019320927797406) (lf 9150593984532266614870) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 105784551419033653416149022) (lf 882806693175001126) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227925)) (node (node (lf 2886000675) (lf 9371810766343270563868) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 630578721601978376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 61029942616135) (lf 3375445)))) (node (node (node (node (lf 548899) (lf 3490145) (lf 548899) (lf 548899)) (node (lf 125355869642914) (lf 112155286732840) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893214411) (lf 6125039683181291503624) (lf 13893214411) (lf 13893214411)) (lf 62129454243941)) (node (node (lf 1269899) (lf 16644104312) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1144008871808286764) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 8781316788803793485836) (lf 14295916691) (lf 14295916691)) (lf 1974385)) (node (node (lf 14161207443) (lf 11543150636) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 1080989262411497524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900407449987498056) (lf 8191246163922941165590) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 69826975096895)) (node (node (lf 4228128799) (lf 123159932829786) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 1103472078591655956) (lf 15235326147) (lf 15235326147)) (node (lf 8265145767599913156766) (lf 882806693846089776) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227943))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 105557948629032) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 7305658325498614562824) (lf 112713566560397) (lf 112713566560397)) (lf 66528037642313)) (node (node (lf 385041) (lf 9328607284) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 9371900847131911159852) (lf 1450033) (lf 1450033)) (node (lf 121510599237829) (lf 828755799320117260) (lf 121510599237829) (lf 121510599237829)) (lf 2007251)) (node (node (lf 1237015) (lf 15301640244) (lf 1237015) (lf 1237015)) (node (lf 532533) (lf 1144039658134208570) (lf 532533) (lf 532533)) (node (lf 122610379350219) (lf 7305703374689027883040) (lf 122610379350219) (lf 122610379350219)) (lf 3227907)) (node (node (lf 14966579351) (lf 774704901707366428) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 134701315325990) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101304993) (lf 972886383511928902) (lf 15101304993) (lf 15101304993)) (lf 3473717))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 1117009263874179112) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 101164197412872) (lf 7449862223) (lf 7449862223)) (lf 1941733)) (node (node (lf 1695879) (lf 1117010364392734806) (lf 1695879) (lf 1695879)) (node (lf 1080969475564880044) (lf 116553870164020) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122610110882003) (lf 828750302298767380) (lf 122610110882003) (lf 122610110882003)) (lf 8121147447)) (node (node (lf 50031738740763) (lf 15435874362) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372719) (lf 1144037459110920264) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305045) (lf 7231916400593078714404) (lf 15101305045) (lf 15101305045)) (lf 3244301)) (node (node (lf 123705863938193) (lf 819740897981153308) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687899719) (lf 1103500669249847366) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603338648727339076) (lf 1071964470836527172) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3342663))) (node (node (node (lf 9740061023700435124228) (lf 12214919222) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390292621) (lf 954857684640104492) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174915729) (lf 1071931485487693832) (lf 16174915729) (lf 16174915729)) (lf 16175194343)) (node (node (lf 10805715081) (lf 125354795368476) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957927) (lf 981896874993221684) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 8191327227616722354196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2039929)) (node (node (lf 2214830093) (lf 16643981384) (lf 2214830093) (lf 2214830093)) (node (lf 1441187619047604256) (lf 9371981942711529554020) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025195735) (lf 999900283486847014) (lf 123710025195735) (lf 123710025195735)) (lf 3227927)) (node (node (lf 15235063971) (lf 9150620974244193681436) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745223) (lf 6124985639985762959368) (lf 57730333745223) (lf 57730333745223)) (lf 65427854647335) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 125351036878888) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698504387) (lf 7305631303900850290696) (lf 14698504387) (lf 14698504387)) (lf 66528037642343)) (node (node (lf 80999653353768227677749252) (lf 1026906486007955484) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 8855301941074556616748) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 7010456379322219577356) (lf 14698569923) (lf 14698569923)) (lf 202317723664432)) (node (node (lf 1220629) (lf 125355869110316) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 1117024657037197364) (lf 12886417590) (lf 12886417590)) (node (lf 136904298930389) (lf 7010483408616565243930) (lf 136904298930389) (lf 136904298930389)) (lf 1720444884563509310)) (node (node (lf 6375596059) (lf 139653010145376) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 1103490770423824406) (lf 14161633475) (lf 14161633475)) (node (lf 9371950412022486253726) (lf 855780693203468336) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3457321))) (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1080969471201902632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906480325) (lf 7305676339897124077576) (lf 15906480325) (lf 15906480325)) (lf 16040960203)) (node (node (lf 647215) (lf 864791193073483830) (lf 647215) (lf 647215)) (node (lf 62126769446953) (lf 8486529189186280128556) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002018649834406084) (lf 891813890684928012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023603)) (node (node (lf 10256777044239291965446) (lf 17046683700) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 434205) (lf 981901273039798344) (lf 434205) (lf 434205)) (node (lf 122610245066907) (lf 101165808025632) (lf 122610245066907) (lf 122610245066907)) (lf 3482023)) (node (node (lf 35736342749213) (lf 819740897712701468) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840311429) (lf 134703329247300) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 118759604682840) (lf 6913040483) (lf 6913040483)) (lf 3277119))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994520702001000833034) (lf 1117018059967332392) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1958095) (lf 7969876220142187741192) (lf 1958095) (lf 1958095)) (lf 16175177933)) (node (node (lf 7600842271574581133446) (lf 1117015861950873696) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564863632) (lf 136347495383092) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 135804250415303) (lf 6494001592850987663380) (lf 135804250415303) (lf 135804250415303)) (lf 7986798679)) (node (node (lf 120407194837147) (lf 12885491776) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200686117023) (lf 1080990361923141704) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832803997) (lf 972878685588357156) (lf 14832803997) (lf 14832803997)) (lf 3162383)) (node (node (lf 1008894837821505680) (lf 918820090991296540) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217821735768226848774) (lf 5460866824533992112136) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 125909316706469) (lf 972886378143219782) (lf 125909316706469) (lf 125909316706469)) (lf 3490121))) (node (node (node (lf 9740205152083120300038) (lf 12886007872) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130304007577741) (lf 1080958476085526572) (lf 130304007577741) (lf 130304007577741)) (node (lf 131955221430416) (lf 6051198665889813790732) (lf 131955221430416) (lf 131955221430416)) (lf 140203907735783)) (node (node (lf 1319057) (lf 139648446742556) (lf 1319057) (lf 1319057)) (node (lf 135802505339063) (lf 1008922871206674484) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348821) (lf 7305631311597431685142) (lf 53332287348821) (lf 53332287348821)) (lf 206716307046488)) (node (node (lf 86322065875085) (lf 119860995244116) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288670369) (lf 1103463281693196296) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202833862871) (lf 7305793449980110340134) (lf 140202833862871) (lf 140202833862871)) (lf 3162395)) (node (node (lf 12013887651) (lf 94562832187432) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 7969660047360073564168) (lf 48933166948361) (lf 48933166948361)) (lf 131407143526567) (lf 3227993))))) (node (node (node (node (node (lf 548869) (lf 3211615) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 1026915279751708712) (lf 55528357437477) (lf 55528357437477)) (node (lf 12101532535098123517960) (lf 7231799291609604079624) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 135805189808295)) (node (node (lf 9664798854) (lf 14228217940) (lf 9664798854) (lf 9664798854)) (node (lf 1062944631225090188) (lf 9371765739143089799212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 7010429357724455305228) (lf 5839167571) (lf 5839167571)) (lf 17114718439)) (node (node (lf 1812127763) (lf 12885426216) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 1008923970718318644) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 792716004769005590) (lf 66526426882121) (lf 66526426882121)) (lf 1121531563521802424)) (node (node (lf 990879889489084564) (lf 136353669906516) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1597507) (lf 1103500665089097736) (lf 1597507) (lf 1597507)) (node (lf 140202699612375) (lf 8191327237512327004198) (lf 140202699612375) (lf 140202699612375)) (lf 3178785))) (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 100059450884136) (lf 56628540153895) (lf 56628540153895)) (node (lf 182524098199564) (lf 828752500516749320) (lf 182524098199564) (lf 182524098199564)) (lf 57731273269289)) (node (node (lf 112711552868493) (lf 117656804573224) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 1080958476085690412) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 7305631306099873546252) (lf 46734814781461) (lf 46734814781461)) (lf 974931)) (node (node (lf 117108525670533) (lf 12885426228) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644571321) (lf 116553870278714) (lf 16644571321) (lf 16644571321)) (node (lf 136354476007636) (lf 8191327230915257237530) (lf 136354476007636) (lf 136354476007636)) (lf 140204243271902)) (node (node (lf 10805829783) (lf 85765799608348) (lf 10805829783) (lf 10805829783)) (node (lf 46734412161093) (lf 1103490771094913056) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315872) (lf 891809490222497840) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3326251))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128487) (lf 126450682888232) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854107422429315212) (lf 7969786148149640167432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15235375275)) (node (node (lf 1433745) (lf 126452897726536) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 963870381587218484) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775721031) (lf 891789699013197836) (lf 52232775721031) (lf 52232775721031)) (lf 2040053)) (node (node (lf 819742003734659206) (lf 589882) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956087) (lf 1008923970718318664) (lf 69823350956087) (lf 69823350956087)) (node (lf 999920078253801626) (lf 8191327234213792120864) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211529)) (node (node (lf 10625756967207516225564) (lf 954848888547082268) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1026937276495052932) (lf 1103500668712976446) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892579) (lf 891817186803892286) (lf 1892579) (lf 1892579)) (lf 3195205))) (node (node (node (lf 581639) (lf 10470088732) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 1117024657037197352) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 7969885227341442498568) (lf 16040714439) (lf 16040714439)) (lf 1957999)) (node (node (lf 2214731785) (lf 10469408796) (lf 2214731785) (lf 2214731785)) (node (lf 100067571941522) (lf 112155286896692) (lf 100067571941522) (lf 100067571941522)) (node (lf 135804653068487) (lf 101165002719252) (lf 135804653068487) (lf 135804653068487)) (lf 16712130743)) (node (node (lf 981870491076804746) (lf 14227767368) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1144019871287656606) (lf 9150593983432754987092) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 69825498701915) (lf 7010555472807673069606) (lf 69825498701915) (lf 69825498701915)) (lf 3326223)) (node (node (lf 1335331) (lf 1080949679992553500) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 828739306377019400) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 9003074083391570215076) (lf 3342667)))) (node (node (node (node (lf 548875) (lf 3375457) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 3892740136) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175202411205714526218) (lf 675614717875765256) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1108012517094375590)) (node (node (lf 352267) (lf 15301927012) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 954857684640153644) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 7969660049559096819724) (lf 14430150867) (lf 14430150867)) (lf 140203773452495)) (node (node (lf 14161191059) (lf 15435874344) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1080987063388209204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 7305793441184017317910) (lf 66526963769417) (lf 66526963769417)) (lf 1941725)) (node (node (lf 1302559) (lf 126458199326806) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 1103490769752735756) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579599) (lf 882806693443436586) (lf 140202699579599) (lf 140202699579599)) (lf 3195173))) (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 4832313384) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15906480331) (lf 828753600028393480) (lf 15906480331) (lf 15906480331)) (lf 66527500738633)) (node (node (lf 7527046280383705464964) (lf 94567328546860) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 8412670155297269645356) (lf 12819226791) (lf 12819226791)) (node (lf 12544182333624451366932) (lf 828753600296828940) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1666396739890462770)) (node (node (lf 116558232961156) (lf 14362001460) (lf 116558232961156) (lf 116558232961156)) (node (lf 483381) (lf 1008922871206674490) (lf 483381) (lf 483381)) (node (lf 1558297154224275482) (lf 7305658338692754096160) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162371)) (node (node (lf 12819095707) (lf 1080949679992406044) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 134701181108260) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025179297) (lf 104465953521726) (lf 123710025179297) (lf 123710025179297)) (lf 3260721))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 954875276826345512) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731147) (lf 909828288926007304) (lf 7449731147) (lf 7449731147)) (lf 129757540335786)) (node (node (lf 1695883) (lf 1117009264881107028) (lf 1695883) (lf 1695883)) (node (lf 132503030833297) (lf 105557411708980) (lf 132503030833297) (lf 132503030833297)) (node (lf 65427317907479) (lf 7010456383720266088468) (lf 65427317907479) (lf 65427317907479)) (lf 8523817079)) (node (node (lf 7896026205551422750854) (lf 14630469690) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 96111964126363120197550110) (lf 1035947767908483144) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 828755800930730020) (lf 14832853205) (lf 14832853205)) (lf 3326217)) (node (node (lf 123705863954589) (lf 1080949679992504348) (lf 123705863954589) (lf 123705863954589)) (node (lf 47833655337027) (lf 1103503967650562116) (lf 47833655337027) (lf 47833655337027)) (node (lf 1859747) (lf 8191327254005001420868) (lf 1859747) (lf 1859747)) (lf 3227975))) (node (node (node (lf 1630343) (lf 425991) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 864785690750517292) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079631) (lf 8191327221019652587528) (lf 16175079631) (lf 16175079631)) (lf 13503584177088541343790)) (node (node (lf 10805715085) (lf 116558702215196) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 131948912115764) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 7969885233938512265236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577781975)) (node (node (lf 18143888236557) (lf 15301640264) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 9371981940512506298464) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424664121374) (lf 891813892429758502) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326229)) (node (node (lf 11208532131) (lf 8486421093999130017820) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 5534689829625983565832) (lf 48933166964805) (lf 48933166964805)) (lf 61029942616103) (lf 3391829)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 116553870114856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698520779) (lf 6493974564656153624584) (lf 14698520779) (lf 14698520779)) (lf 66527500755045)) (node (node (lf 1400971) (lf 17046757502) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 7822284272944942678060) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 828744804203675660) (lf 14698602707) (lf 14698602707)) (lf 62129856913457)) (node (node (lf 12013756563) (lf 11543199788) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1117018059967332404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 891795196571336726) (lf 123709622509781) (lf 123709622509781)) (lf 69826438225983)) (node (node (lf 6375612447) (lf 139652607492186) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 1103489670777962516) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161194654) (lf 891813893100847152) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3260711))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 954868679756480552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849485) (lf 7969741112153366380552) (lf 121509793849485) (lf 121509793849485)) (lf 66528037642281)) (node (node (lf 647185) (lf 112159514787892) (lf 647185) (lf 647185)) (node (lf 35737416605737) (lf 8855419034664868462636) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237781) (lf 765688909446594572) (lf 121510599237781) (lf 121510599237781)) (lf 2007219)) (node (node (lf 10256632915856606773254) (lf 15435874356) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 532525) (lf 1144046255204073530) (lf 532525) (lf 532525)) (node (lf 122610379350171) (lf 792721502327144480) (lf 122610379350171) (lf 122610379350171)) (lf 3252619)) (node (node (lf 14966841503) (lf 774704902646890524) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 1103489672254357546) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101272225) (lf 108864000032838) (lf 15101272225) (lf 15101272225)) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 32438747504683) (lf 1026943867054456872) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695947) (lf 7305766411889671651336) (lf 1695947) (lf 1695947)) (lf 1941709)) (node (node (lf 1433759) (lf 1144031961552699403) (lf 1433759) (lf 1433759)) (node (lf 1080961229026328720) (lf 117653516009524) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441748167) (lf 7010483405318030360596) (lf 119311441748167) (lf 119311441748167)) (lf 8523800679)) (node (node (lf 85231410240267290920763402) (lf 16107044922) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691372703) (lf 1035953265466703944) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 792723701350400036) (lf 15101305037) (lf 15101305037)) (lf 3260685)) (node (node (lf 123708011454621) (lf 7084369465202851627036) (lf 123708011454621) (lf 123708011454621)) (node (lf 98530627489893313900199942) (lf 134703462809670) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603338648727339044) (lf 7969903275824812474438) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3375433))) (node (node (node (lf 9740205138888510980100) (lf 475143) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 1008900880973856812) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079569) (lf 5534689831825006821388) (lf 16175079569) (lf 16175079569)) (lf 17114734831)) (node (node (lf 11879456905) (lf 126454307012636) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957911) (lf 1008918473160097844) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 972858890352525332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1693419988264484952)) (node (node (lf 1946329101) (lf 17046683720) (lf 1946329101) (lf 1946329101)) (node (lf 106115691389105) (lf 9150666049822886068324) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195727) (lf 101166210678822) (lf 123710025195727) (lf 123710025195727)) (lf 3277079)) (node (node (lf 11476983971) (lf 94561490010152) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 6493920521460625080328) (lf 48933166964745) (lf 48933166964745)) (lf 108203214782563847118798886) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 126450682724392) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 7969714090555602108424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129454243913)) (node (node (lf 81000833945388945089052676) (lf 9060122664) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 9150449846254446313516) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 7305604284502109274124) (lf 14698569875) (lf 14698569875)) (lf 16175194289)) (node (node (lf 46732801187861) (lf 131952938975276) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261814) (lf 1144046255204073524) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117015867454570708) (lf 7305631313796454940698) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 140204310388959)) (node (node (lf 4228112407) (lf 136354743648356) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 1103500666028621846) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 7305793455477668479024) (lf 1843297) (lf 1843297)) (lf 3162411))) (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 1144019866924613672) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758931085) (lf 828759097586614280) (lf 13758931085) (lf 13758931085)) (lf 16040960171)) (node (node (lf 81605370723245044590002182) (lf 1116992772206690358) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 8855464070661142249516) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834406036) (lf 101164465848332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1859795)) (node (node (lf 84023517546408279781031942) (lf 12214288438) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 368669) (lf 1008922871206674504) (lf 368669) (lf 368669)) (node (lf 122610245001371) (lf 7305793446681575456800) (lf 122610245001371) (lf 122610245001371)) (lf 3514795)) (node (node (lf 53328528777233) (lf 85765799706652) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377182341) (lf 134703463465030) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 122058139566174) (lf 15504023779) (lf 15504023779)) (lf 3309887))) (node (node (node (lf 1105927) (lf 1105931) (lf 1105927) (lf 1105927)) (node (lf 10994520702000933650442) (lf 1144039658134208552) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893198023) (lf 8191237149027105013768) (lf 13893198023) (lf 13893198023)) (lf 16175177901)) (node (node (lf 1187857) (lf 1144037459715145824) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 139646432919604) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 828753600833699860) (lf 119311441649815) (lf 119311441649815)) (lf 7986798647)) (node (node (lf 120407060603027) (lf 116561118134336) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551833775) (lf 1117019159478976584) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832738461) (lf 101166076461092) (lf 14832738461) (lf 14832738461)) (lf 3211535)) (node (node (lf 1008911880453079196) (lf 954848888547131420) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98531217821735768159698950) (lf 5682227753418909384712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307497435301) (lf 999907975907491910) (lf 130307497435301) (lf 130307497435301)) (lf 3162443))) (node (node (node (lf 79174032212100) (lf 1105992) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739076749) (lf 1116987273641361452) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069697327248) (lf 6124985642184786214924) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 132507192058063)) (node (node (lf 1450129) (lf 11543085096) (lf 1450129) (lf 1450129)) (node (lf 101717107859607) (lf 1026937269984591924) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 6494001593950499291158) (lf 48934106603593) (lf 48934106603593)) (lf 136905775325369)) (node (node (lf 88521223348365) (lf 123159530176596) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624272048) (lf 1103464381204840456) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025162911) (lf 8191237165519779430438) (lf 123710025162911) (lf 123710025162911)) (lf 3195163)) (node (node (lf 15235113123) (lf 918828887084204072) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 8191020976244990836744) (lf 57729259970569) (lf 57729259970569)) (lf 127008828350631) (lf 3277145))))))
set_option maxRecDepth 524288 in
private def p29750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3440434f5381fe3d4622c80dc9e9f03fc7a6c45b01b901fe012801f00fd1cee39d80a09e9703dc7a4c069010d3c3e4ea834713b51dd60248e188113013c044476180c202fc030876110821dd478781369e8f0dc40e14f45879a18227a1c08f1d813d063e587449e7f3b9c0e44f3d871a104a74ece9d017d3cee14a8e729e7303fc79a4f378f9a1f8642987e09e6b025c15080dc8ebb018405f875d10a21d1403c80051e113cce16780dc9e631c5c2b94e9f817e3a7c09c47cf817e1d743b0885110821d143e78077000e0f5a797c0ff1e553cb628b83c29e5701b415180dc9e4b066c0468f249e5303fc06e4f2785de1e62792c1071e470bbc7604f2181920b6a78fc2ed06d93c7601c80a09e1b03a42258f0c9e3703a422885f11e193c6605f87610e9201e278bc59f08f51d9e3b380be9e2b1c5c1a94f138972149a788c06102713c3e17682349e1b09441fc873780c21cda785c75d017d3c2610e822c944f0d145134f0780c2090401e80749e0b1d243d64f0381ce091414787989e03018401f83ff00ed3bfe1b882c29d07063c06280d70e2e19c41a8869506de0b6a3ccc0611d5a202c3cc822b002200147414ead80c21d343bc8eac9d3b3a741174efd8e2e0d423dec82d0f791e9640587a49df701ac0da84db02913be60f882849ceb042473a47d58f821f5239dc73b017d3bde02982771deb07c4109475f8ebe02fa779cec303853bc637a83229ddf0184070809d00ee3bb63a487549dd7041c09b425986560962733c06d1ccd1e7624484aa84a73b7c129879d10953ba603080e70326070c09b8ee79d421e2a772c2cd04251d663d2880b0eb13b8e2b387b89dc30a8c11a479d90761e7239fc73f0fe9399e1518e669dbf1b3c37c480190aa200276ec6670c1538be24186fa908f212442347658eca02fa3f7c8550fdd1e7e3cf8e2f057d3b6e0eb83829db31b642b4871c9daf06bc1b64e6b8c2e37e272dc0ef1cd5215e42c88571cb51dae3b588530e8d3b5622e80dc9d1711a42cc49b5865e26d273ac06b036639d23d0c0bf1d161e82769c8510f3d3b461978a809d9f01340404ecd8b5a13d2765c06901f2021a764c1b701b93b1e0f685f304613b1642087949d871e2c3a4c8410e913ae603282451d710216034804b01093b0603180bf1d3e04fa75fc0fd0b6e078a75ec0d906d91eae3d087ab05813aee0258e189d7300ec03a475390a61d4a737ce6f058139e63578e7910353ade42987a09d3b3a743ca4eb183ae0e1274cc0651d611e460c8816f017e027c39dc75d10a21d42398c7910f321cc439d87450fa63a6275ac761017d1cde05f875d0ec21cc439b87450f9e3a6674c80789d6721043e74eb183da08b2757c38d099a0f7a756c075000604da755c04d1c213aa63a987ab90a61eaa753c04b00fd3a9604c8ea388ae037274dce9b017d3a8642087749d3f1dd474ec8410ec13a6e3b18e27026d1ec639d87b09d33001c1ec4e6b812605fc735477190a21dc274bc063007a039c74ac0751cdb02fc73687448f0720b43c14e938092384273fce7f0f213a460cc81369d1f21443c8477f90a61dfa3e5c8510f953a3605f877f1d17214c3af4e898f0e0712743c0eb038602fc736878682cb02540b24e858212051a3bbc777105a1e5a741c13700ea3a063b88e7f90a21d1273ec7891cf7214c3b54e7990b220fa73bc73b0f3139d617d8146843b1e6405f873b0ec9085610a801f043905a604a81689ce707b41154169822205a2738c2bf1cdf02fc3d48e6d90a21d72735c051015539a603682af1ccf07bc11a4839897204ba39ec73d1071399601080330425398e0278080810703b40414e6181ee0b5a6f7c09502d10d9e3678dee86cb0d9c06b83649c7719f439447b98a1e18d471d47418e821ee272fc6cb0a321c120fcc1f903f61b1239fc73f10991d0e3a188569cbb1b4431186f69cb71b3c38e4e59908a1ece42a87b28e871d0c42186fa8dbb1b741ea84d29caf1b9c363831b0e093956548832f14f11c0636387009ca707d401a4e518db61c723dbc8590f6d393e2d187ef10aa2042726c5510e211fc642487f09c971b843944e4981fa0e12723c4d30fda1fde42c87f69c8b0e0c721c2d105920372720c6b31bf938fe15582649c7b1c6434c885710b220ca71dc6f71c73168c241c8471092204a23cc4790192120a71bc4ff1c6b121c2554e33803a00c41e14e3189d2138408d44f7872e13da717c8510f5138b606480d903b938ae03783e70dde0f92714c7d11c4f20b43bb4e25819e035401a41f583e607d43624e2380de117c1f24e218dc21b942c94e1f88d2037270ec45b1c3706ac2ca47078dc61c1a2d2c5670b49386607a8e10900b214440241e5821204aa0efc1e5018a077a70bc6650e211c2636387089c2b16c4709c45b0901384603480829c1f0a9c34944f78132117c20f44f189ee1aec2784e0d8b6a1c42705c5ab0e21381604c83911c09382622c859780de0e3c1f345938b2e03642c94e07835616c422d8598810301a407c80809c0b10ac22b841e9c0711641f24e018cca37fe35a8dfd8abe1c426fdc1f704c937e637c85d71bef211440ec855103937d635a86651be7155c3884df18c0a379a6f7c6f91bdb1c6c4218deb90b2215a6f4c6bf0d76183c30482b10469125624984950069379e0fb82a90479379628183d50805) (ReplayFast.packedGroup 6 0x222814c1ad028d409e0cf82ef026d409624b854d0aea150a811c10b034a05e40b05021871e3e962748fa49f5b19547d6501f82c2059408c85428f5709a40f587aaa03b0b5c06d847c9ddf0a540f6832b05de3bba80dc665203316cc3884f6f8b9e3dba809c2a72025405e2fd86010d89405626f8fbaa0271a7c16d4e5b81f6396c0bf805104fa02b409990118ab6403e3658710a01b024c0c5500b8aba1c421cdc39b07321b123d0c08f052e0cac3d04e7f9cfe08b2775c2ef1dd61ddc11550099e220f0a803c45907cd3e1e13e8f869ddf3bbc12f50058d061c9a801c4890a5940060f48f071cfe08aa7ffc33b02413ff623283ec9ff70e3c26f8e029ff301ac0d980dc9fef16c40f14ff58dd615f43954ff380ee3bb6776809e9fe306d40a34fef8d161c9a7f6c37706c53fae00e8e109d131dc47444fe98b8217827f3c1b3054a0ddc17d83629fcb194c7f1c6770c993f8615382d29eab01ac7aa4fdf8842027a7eec6a10e213f6e14c8eb49fb3036c23d4fd781f611ec23e86a11c193f56706847a9fa716c40f04fd18cba1c427e7c32b0336055a7e6c65f050d3f2e15281b71e9d3f2632e8dfc9f8f06dc70f4fc587120f5a7e1c67901b93f0626281489f7f016c1e14f73836601ac7b94fbd8bd60f9a7ddc14900620f927dcc1c5013e3ede3a987889f6b0bb41174fb3851e17bc7d8c6970cd9387e1598e1e9f5f119427483ea9f5b17043274fab8eda1d527d4c6530c9d3e9e76181c49f4b11941f24fa38efa0562792c7490eda3a8479280768eb303ac0b9804104d61d627d0c45908f53e7e1c783c29f3b1b1c3884ee78b4213240e28ee702713e6e09c87710ed13e66266813e9f2f205c7444f958952048a7c4cf8906c53e4e26d814c9f2300941094f8f898a17ac1f64f8d84fe1c427c5c55b0e21165e23385969ddf3bbc3d14f8985661c9a7c3c443015d3e1637587269f070acc7c0c46701b91eae14687ab04b53dfe32b87109efb1c94159836a9ef711043884f79820e06443aa87571d421e3409b81c305da3d761b783629ea70e3c1e24f3d81e610fc0574f31871e0f1a3acc09d0eb2096a3cfc08f04d207ac3cf4f25824613fc09c4f1d83061c4278dc55703c13c461ca83930d893c3603a8e811d213c2e375857d0e4d3c260258e109e0720542d14eff81fa11ea777cec51e750c5e1978120861f0c3c35e83168ec301b43b04e8388aa3a0a3cfc28d0f3d1cee045873a9d8f01947844e9d80ca3a723c8c0e30f213abe0488f0c9d4f0a3c78d473180ce1cc274bc1931d2d1e56032879484b3023c12c485985223bfa42ac0911e79214e22a8f3090a30a6c792484980ce3b1a420c44d1d5d20fe0458eee9077064c7ae483180de3d4a417c1931e2120b60c98f029053022c78e407980c201e203ac06100e901ee030807a80ef018403b407d80c201f20abc08d02ad08ae032822a8143022c050425b811e096a0acc08d02b1056e046815a87b7019c1ed43d980ce0f6204ec08b0139103e048840e87af019c1eb43df80ce0f7a1eec06707b908c60328230845b0194116422f80ca08ba09fc063027d04e603181388277018c09d413d80c604f209bc063026d1036048840c88230244208409f8116027a051c08b0145097e047825e88270244209425d811e0972413c06b1d4d207e424881e8fd321543f4473590821cd23fec8410ff91db6420876c902f2144785472f90a21cba3efc85110511f1642887de8f871f143e14815902e20523fcc8170ff11fd640b87f48fd7205c3f547dd902e1f72412c83b104d1f6e41d87da904320ec41046af90b21aba406c85910491f063e0883090171f0440647c98f821f22404c80b105d1ffe41688088f8f20b43ff478d905a1e32399c8530e651e3e42987c68e73214c3c746af907e1aba00bc739002d1cd639a80168e671ccc00b472f8e5e005a779c0e700c23bca7bbc32b03360a5c1a74f3b80ca3cea748c10700c63a427b8c1911ee13b860368ee09cbf1b9472f4e3f812e38fa383c6c70e0d380e0378e029c2b03f470a441f8132107a057c093015d178e36485e29be301b46f8423580da08d211ec06d047908e60368238846f01b411b423b80da08ea132c09704c937ee04b8dfa897f1b2c25f43e780de0f9a0a3c06b028d0536035814c829f01ac0a740ad812602b2055c093015502c604980b0829701ac0a5414980d605222f0c6c90bc117a636485e88bcb1b242f245e78d92179a260c6cb098112f636584bc89871b2c26147038d8e1c0a382c6c70e09058e04a816282c302540b04167812a059a1f4c06f07d10fae03783ea87cb01bc1f24f758dc61c02711c3971c4538660278e189bcf01b46f34f7385663b523cfc79f04b53bce77980749d0b069c0358e849ee30234082816d02ad3dbe2e680349d7303a475c4f6d80d6069c0a34f6b852203ac1b882be9dd7066c03282ef1dd538762d88e1c9ed3008c01883e69ecf06ac2d781dc9ecb16bc0ef43ed80de0fb238ac7150df53d8e32c82849ec319dc3964e739d5a1efe40587be8f2b0a6c0cd832b1ce60d4c3ca88410f751f9e3e087e68efb21443be4f5f81160394137804301393d7608181369eb702540d88f4e9eb308246fc4f5780da069c17f81469eab069c06e4e3d80660f223d0c7a104bd1d8e30f8e3c817f1d8c05f4083809201a40414087818a)) (q (ReplayFast.packedGroup 6 0x22ca671c5530e212fde6718bf7049233728bfc33510e13b9600c80251dca0c728bec89110fe0f54444517b8dc21c0a8bcc2450482354a8bbc06f00da41de2df860e8fef44ec83b46dd890e1b742d187f7101d45d632e8f8aa2e71a7c72586e106ee1c0a822c195208945c61478ec68e631cc4116516f8aa606328b6c38907de0f5a8b5c29d045913060108027005a00cc24a84c0a2d3119c1f34d379a6e0914698516781b203240f151658d12171c3045163886a45861c8841ea2bf04140b88158a2bb1bb4394515b8526039475a453d8a7a37ba8acc1f90469455e295815a9e2b068c14f8f14a2ab0664083813ea2a714fc27b5151852a08c28a7c17d026545360cf813e8cdb1f04336514b831240dc0858deea24715f47858ff50a2e445c88591231d0a0c1424786cb09de12f470485fb0d8923d649a88f5023e26028a4c845103a17528a3c67d228b1ba43935143891e450637986c48d5b1ab41754e598dda0d6439547b5892e150c84b84f88d5318a435488210bae1a9435686f91cb20baa354c7b510960bac35486f8a27f06a4860513d8d9e1bda89dc5090c5617661d5908c894f1aac25385d8a27306240c38051015d44de20b8446a26b18642de85d5084a1fac41150938bc6178402d9092a2671704130864aa2631bcc277512f8ace14b2896c66501520a12895c2b50d3539fe6178d6d07e635ba40fc81f106d22d645a80990036025c0158fad043122d64578093012e196414348b19cfe01e2457c8af116a22c271dc6e91c7532d61378cb4a253081c2ed51278dc61c0a892c51b199d22be19888aea247123c2be86eb09e544866f5871a994b194c652511f8fea12aa88ec0930052006c04a812f0315446e32d871099ab19d43514ccd99aa33340b78c84a227153488948af865e22ba66bc093012e0a14140866319ad44660498097059a3f8a888c093012a444245ac33b1169445e2aa851721014456227867110121d92889c099012a15e42a351118ab2075c0c44887813202542a7911090d321a4439811f110d44462488548a21f1c3c0c4510d807201d2884c0930036025c015871120a3410c1434fe38cbe0a1268ec44b20a1335e00d802b0431329604c80971fc5327664e910919ae05c46524c9d993a3472427c27b05ad1d063a0884ea21715f42dc452f8ace14ba667c6e50e0932766678173193944260b6816f190d32a60b88ca8a20f0aa40fb8236a20b3c04881ce81026d440615190faa1ff01540574a4f94a6293c1d48a4283fb07f40ff86c4a1fb023c1468764a1f707bc11b50f988960e341ef8f37082543de2d7859aa1eb03fc23f472f80ca07a439750f381f60df416950f1889e0e342f983dea1df17cc1ee50ed820e3a7a875c091089a205a874c2511aed439e14d81a31d6943960d78160a1c703ec870c1a901b9437e07d90dd8356037286dc2a104e643660f88264a1af32fc0208ce690af215c42150d5891214ba869c6290bb637de6fb86f8a19301ac86450cba1960c92868c69b219f1cf442550cb8dca06a48654da19b420f5a866c6510cae107a865c1e30a360c7438250c980de13c2863c52b0819431602b812ea187181411e41578332041c0ab4fdf81c200e47e985b108f605ac7ef4f95808e3e52860c0970556037285fc4f70cae192a85ece05191942ee15782348ed70ff4254876b00ed42e6081810718f11dae3b581229d3f018c74f50b780b600d285ac6f10d8942ce14681eb04d2096a858c4530bda0f62754cea9058142be26c846507d5425e22f9096963b06bc1558362962f09f416ec0f1015d0b5616e80c705a92c562af80a90319288e58a8b1d144618b458b4b1d8c6e18a450e4b15963a28843188b14a15b0a941b650ab9f960e12854cdeb0e312a5656f833b1529429e2de85d6a14b205442e50a38aaa1c42850c5550979427e3738702a13b125c2a2413382160582096c133003a04b284dc491097942663298710a12f0e5c1f343cb8cb21c421e0c3c100420f2a84ac0f3015d424e1c883c2a123153c24884bea11f105c812508d8fde20742ea86ab0955422e3648710a113124426150878772130a842c6f30625420e35f85e30bc2016c1c983c2a103123c25f507f8b82192283ec1d7070141ee2a884170a8541e63f7856920ef20442d145318ace14c283ac84d0df541ce1558368824f049c26150718a1612b408e818d037616a2837c4910a8541b635d85429e670b1c79950638d0a1a0c83141d58d0a03720e7c1d5039e0372835c63d0e2141a61668382918717042f148b991720cbc46150678122022c213506588b6418e23b80dc9daf0aac76b506180ca1f4c7598e7720bf3ad4006822ca0bb0244227881681df024c07780dca0b7007410950598aa2152282bc38f07c9415602a80aca0a7015c10c4fd381fa3f4a828c38d07f2413e1ec8f4100f141360d580fd1e99210603184cd108238a409f504b8082018c0719047107641263b88750a08f05cc04e504585220dc41a750438d920862820c03f01d209441ff8078a07f171c324503d85220dc43b287bf069d40ee0728423008a028281cc0e50846011439d50378ab2063281ac03f07e60f646d0cf4100ed367e6d08da507fa367a6d0c3f307ee3682819c049015916162c284970a8540c60d6811102c140be3328446a05b1bac3944fb7813a3edc0e2502b81ee) (ReplayFast.packedGroup 6 0x107a8d0c8df08020ff43088839233616ac0378dcd17ae467e388917f81aa030c21e917f08f940061209000a33701bc6ed84011bbd46460cf8f2690af215c76f518d804e006425d8f8b8aae0f0a67cc5f31121237e308883911be0354061806f00d233e423e8f8b23220fd41fd8b85231a316a8c8cf8b2152312c06180d508fa46368bf8e0aa15301bc0348c6b07de31827c5c0c301aa11f42d58069170e01bc633871118e245fc1f88c5c9e6f006484a8f138cbe1c4267cc6111072237c67c8f1300de01a45c38b8507de2e0a789c6571c15393603483ef07ea31826e5c23f22e133e6308883911be10f46258e0a99e31b843804ced8d0e1ca2625c02700321b2c36483c691bf01a40378c6918de0fd463948398c2222fc0378069107216b46348c7307e2237c62f4bff80460064365812e9073184441c83ff07e601bc2d68dde9073184445f85ad10712fce0138019078e19841e148df897222ca41cc06f0046006446f88391b95237e1fc88b30972374a46ecc5507e2312a2fac37511ba0f542fa85f311a21bdc5f988432152237a5f7c3f907e6374246cc3ff1bb9235606a80c308f51846308888c917f22fc308806900de2fec67880d501a2030c679840119de16b41ba88dd0902188c31788db11b234c48c6859a917f035406188bf07e60fe41fb8b9719ee33b467c85ad1e6d22fe45f88d506ea2386372851b0e0123560348bff00d223541fa8c0091ab01a45fe85ad00d2235245fc06917fe22fc1ba887f0a4a2ff245fc06900d62fbc45585ad17f922ae26588888c2301a42cf861106ea22ac45f88d597fa0354061847b0db601a45be8f8a917f22ac2cf83750c2201bc034919b170a1b6c8c88c669157167c1ba861101aa0344037806d00d601a427d850f0a12140c78988cf11aa23842788bf31c9a16643799091117e466c61a8227115531d6333806f00da17b430688e10c7622a2631cc7507e2318a3e1c8950df6397437e86cd112218bc3e1519b8c22466a8cec5bf0bc5466e36d80d5018611ec1ba919b0a4e1b2c25b519b80d246643888b8907ea2e1a8ccc0230032156c2af81309893312461c51978a7e37ba3c8c08d0f2146563f08792a3270a6c7934f138a1e142428188d5119e2f663778e4c90eb035406183f307ee37446f1848108f610842158b991bc1184630880d5018601bc5ec919308020ffc43a8bd51e6e372243ac37500de3c4c5e488750a4d464e1ba918700de1b6c5eb83751bba464625b852697b30dd406a80c307e60fe41fb8bd91ba22f4423d86db1f173e2c2934bd987ee0dd43088f1307f20354061847b08761b6c5ec87108c230354061861107e60fe45cb8ced1e6f11ec36d85a697330e3422580d501a217ac698859b0b3213142948f3707bd184606a80c300de2e64679847b0db60ffc2d38ce88c1b184435c860c972f009c00c86cb0d920f1c5cb4fab9f5610041fb8db69f5736d41fc8dbc9b6336c41ff83f31b6d36c66d883f91b65347e0b98faa993f327c68f8171194d327e0b9816d193d463e37e873f1c6d232636487110cc2196c4645087891e156c843518d8dde45da8c5c6cf0e31462620b8648a30f143c44a518386f2078a8bfc0270032197432d83c49a631ba46984f379e6e10328b9c38d081943b60cc90ec982303440118dfd02c52fce3758e4c97e3153c3884be197be2fcc5ee816f17e12f7e5ef8be102e230425efc17302da2f7a7d5c09f1f56048a827c015000a413a84fc65b0bc140d62de85d49f930b341c24e798dce0c6c3814d8785be39e2606c38920690dd66068d8706ea1c0273cc5bd214e1b7c73c487f911a21fc28188889c9b01bc035848f09e9361e06a80d10dca3932606c375213e3f24606806d1b0e21ac1248de2a13f3f24446850310fd3036037806b00d231bc60684cb18d13f261ba8ee580d601bc27888889c9b1b842cd4dad84621ddc09f48b380460064097487d81aa030c23d86db1c9921e636d871090eb1b6c25bc4b70e2121c606a80c308f63e2c36dc0d50186120432e847a86eb0dd427d80d501a2223444b86db213e21d438186e50b3621e41a0887090f336b41a6887890e3217472846db911a0dd444b84fb0032009437f88710db621d418d887d04323f248bb88910dae203e42e871c8db7225c45986db0032009410c821322ee198c44885a3101e37ac38c86670cd21a8c44948b38db60bb4037806d0b46203c6f587190cce18444488ee50cd2224a438c375112e223437f886b09f645cc8bf887d063621d443886db11663c0e38c885d9e062172459c06f00da199c30888910cd2089c44986a1059a230c459888f0c3635328b9c88d00de01b4438917f10fa0c6c43a86db0676168c436880f1bd61c643338611112219a4449865f0d45312611f8c489f930d1443c4d3180de01b433e8610982f45dc1e3437589f60dd406a80c3090211ec8b9865d182b19dc35145a788761c421bac6c701aa030c44f837510fa22340e085a710cd22962ae855f0785206644887c3a2ee223a2d3c4811f9211ea1bac0d10186078c06a8481111a21f42d388190f8601b403488a5184234c48c1824506e922960368069114a30541238375182d22961288d2b06eb0dd434f83411c95227e4528335113d461660a8247182d460e03680691a6e3082695c24904a234aa8c0c871065e21e2459c2050412))) (q (q (ReplayFast.packedGroup 6 0x3e4238ac59f002e039c0e2840581a205ac011806f0302005c1608c9f02c615340b9840522fe33041ff8cc6880b01bc5c78710858305b40b5806f01a2030c0118019015a155c21f82c102c610145e4918c880b030c00c80ad0862155c03783fd080a1ad45ea85ad0a8510160618019015a155c8c642c180de2e8c8c6401780de01a40c0806b170a302408184050e2a319c40c8c1d032604e4750878b002e16cc16080e323310b062d9859f00d201bc0358c0903262e140e281732331005e034806f00d630240c08405103230740c9810302721de43d88e270ee601a40378c1d01aa030c23d86db09021a5400b82c10082011c5f4843f18b50b06210875300d201bc0358c09020601b461a805f10722fa421f8c5b08620b046328c3d071621fa160c0c3003202ac133806d00de01a461a887104ea30a4622823f051e03ac160483982e620e2438c0c3003209dc055401788421d4c034806f00d6302460e810300da30d408e805f003200940b58b1510e22fa421f843118b63194023838b0122005c0f48c291fd2086a43fc08f03da1cca438c0411073038c04f481980de01a438a8c67170a03540618819107211ec36d8dfc907301bc03487150b6e319a40cc0d101861f5e2db81dc8e371bcc18c471580d201bc06880c3004e006438a84a30a1212a462d83c30fae206438d855703b92066034806f00d613ec0688023103222244468c1309e215d40b147d78e2a128c013801900de01a42548c5b0786157c38dcbf300de01a45c287108e2b01a4037811d0e2a1c6c5f48b85018600643eb80ad015619947bd481980d201bc60e816d10cd1f5e27d811d110a22242ae90808e3701a4037806b1812040c38d8c1303323e6c308471b81a2008c6f7471589f601bc0359091119613c42b1857506ea233428788ce8c2301040b88122899f009c00c85551f15122e2ab8fd0880b122c034806f00d630240c0811d0c2216b463484cf00d201bc2d68c6909f631ac6268405112a1bfc28e871508e2224c30f862b10311c56442806f00d2009c00c888307860e9c62d440580de01a4635806d19de188c31a83a11122224c202860d1a621f5c3ed8667112e37ac42587150e351846034806f00d6302463384c90a0e13fc6348895110a16ac38086bb097d12de02080e31a3d122e262806f00d221fc6338521170a21c20c0c06f00d2184441c88df091642a436d8b7d030212dc5fd418196fa1b6c06a80c3090201bc036806b00d211448cf8bf91866301c6308181034213342f88c1b2342310c34f88b30c1a318c469851918e946862f88247051e03ac83083df001e00548b8519f96fa1b6c03483f1096e30028cdc55b091e130a854c48b10722df42d990a8a3332fa48c6cfa70e2142a6388865301aa030c32b847c9f4f035406184431e6f3cdc23e4cf380de01b4377860e96fb01a401180190d9604bc5be4bffa19e1a625ddc06b00d2213e60383f1181d122e037806d09162eec1ff8d85109e2eec1ff848b107201bc6798bff096d3776177882c9b9b3e9c03a44b78046006425b812e9ac31bbc27c484f97760ffc24580d3018601bc43582450482369c6b086a1109d028613780a09b5316dc36d4bbb80de237c245806d1afa2eec67cc24910d533be31186350c5e2244449888f19d7196c674c5bf0bc12eee46f848b00de37320c0c1810e21122e30888df07e60fe45dd84cd03421144245885f00de01b402f8d811996368c34f860d19f23752245c6111072237c1f983f91776133422880d50186120444481a109f6167c28d8517112a221437e88450fde12bc2458489027215b4405877a977701ac6884b9780de01ac35f86b909f1237e41c8b970b66237a5cbc0d5018611ec21d88dfa2fe2e5a453c6c30d7a13e241cc839004e008c00c88a70aae15642aa83c3177604c446f4bfd8da61bea39fc73f09552eee0118019026201bc0348bbb17f60ff46744bbb87ee0fbc5fc48a7907218442b190c901aa030c23d843b114e21fc46fc06f00d22ff467783f319d5229e41c80d50186466423d418181a2030c0c081dc907301ac46f8bbb07f20fdc68c86111072237c5dd83f907ee37742b190c9114e36a26eec06d1b112eee46f806f00da2eec6c184011b092eee46f806f00d62eec623cd130802345a5ddc83911be01bc6238d9f1776467a623c8df048a18442b190c9188e01bc6ee4dc9a2fe2362665c0e9048a0a3c40b8e9f0e8a000c03a48a7899a09144534c478992229a46fc61100de01a446f8c6700d6302c266806d186e20e46238563219231c412388a691bf237c8bf88df172f312c38848df80de01a485483f507f6316a41cc06f00d220e446f8bfb16fa2ff41f7919f17f1237e41c88df07e60fdc5cb919f19d5237e3088563219201bc0358ccb11be33ba41cc6110ac64324037806b00d220e46e48c4d180a22ac6284dc980de3eaa46fc4c9111120e641c861091b323646e484011b9923661fe88d890732ffc41c48bf87e60fe41fb8dd09073158c38888390b721b6a41cc71101aa034c061837d1fae3f7433282d88c2322fc308883911be466c1f983f7234246342d58dcea343237c8cd88392341469e0f68ec6a3430fcc1fb91a1234b312c5e651a187ee0fe41f9871122fe37428cdc6111072237c8cd806f0b5646846eecbd51bba0ffc8cf8dc89d330a5474c51a38862) (ReplayFast.packedGroup 6 0xf4c88b85751c9a009c00c8c4b044645fc1d28c1107850f4e4468375230d0e9608e806917be0614433427d8302040c00b811d00d209f460f8193074a0f4c1e8844b1122222409c8c6d17b21dcc46788850ea631741d38047110620e42188bea874b01a40c0811d04fa307c5c3806d186e005c06a80c300be31c41f88c5d119e088c6368beb071a08a40b9842110ce40dc23d427d80d22e1c00b827d00d216c486482c118dd09f606a80d1018611ec36d8dfd03b9089688b888880e701a4039801711ba01a40358073180a01b46178b81002e035406183a5084210ac21d8c4f08960e341128481099e1dcc13e81a118a63f7462a8b99187e17c412388a8899f1f84207427d80e601a402f818100da30bc0358c051702088c5f383a50842005c2158c4f08960e341148c19044a040c09c84c5099a314c43e8e1c845301040458103032620e407187550ea23a8439a8817045204da112c3a50842060403480731702088c5f3804100d63014081827d183208940c98839098a1d54750813884fb01cc00b80690b6e16c462890c904f90e960c0811d01aa030c013801908f60f0c88b822484fb314c2638888844b01a40358073180a005c455888918a213342d68c52844745fc06a80c3087e11ec110c4cf0e2101ce110807310d508860378db1189609f400b83f903020354061806f00da009c00c8fab1aee3ae46cd82211b7610ac23d847d1e5a1a7c306917c8443005c1fc827d030201b46bb8eb91b363c1c6af806b1a1a040c0378fab007601d402f809108960e341108773204e36bc1118d3d1076064c46582251d69088e06a80c30b6e0dec23d8481074a3f72110c06b1a1a01b46bb80d30186017c399887f044608846c98e9b04e6064c0cf82d31a7a0dec6d7427d802e0fe406a80c300de1d143e28db11f5609f42db847b084210ac6dd844b071a103a160c4cd111109f63a287710e8e060401d801707ee0474036806b00be217c1608d391a1635cc467883b0326040c6dc844b071a09f439942c1830201ac62587470ea6005c01d83f701aa030c8bf901908f62234210843f0e2a0b042b183751c721f0a38accfb1072325a160c18110be1d143b8801702060b0469d83cf83420e8e26681388583060408187450ee21d1c01d801700da017c417883b03260f3c26683d10e6635d413ec229102d005e037801704fa36c4432801700de3eac13ec27d002e01bc38a8871058236942008da6858321c41608c4b04fa060400b87f900de035406183a30e5e3f523fcc899020603a408e80d501a2030c037806d00be227446787f9080236146ec828f1d721d143a387710ea6409c6e383791fbe226c6ef47f981d2035406880c300de01b402f8d830ff2375c1478eb906f21d143a387531fbe226c6ed48cf804e0064466c42b1c0a22ce84883c2913b331c2008cc491370684875489980de01ac623487185822196625881904f9218e137809c858309f400b806f0582236440cc0d501a2030c6d485b703ba37f423d47f981d201bc036806b1a26360c6e28245051e464238ac7f905821c523fccda90e5f01bc6e4471581aa3f5c1be8711074b0344061855f1e350e8e21f88d8858301bc625887084fb005c0c0806f05820e9469a83a30e2a09f439780c3003202b40378ba701aa1c442ac847a8e5f1c5413e806f174e3dea38ac06f0186006405787151a890e8e037806b19fa040c0368d2f0076017c0138019194e022c070872f0ff21d5404e809f04ce108440c8d291e0e07a43a387331cf60e8c0918d3f09460f0a3fcc06f194e03840368d2f00761d2403a82491a891cbe03780d1004605ac3fc43a5830201bc160801701a2008c1d2816b0e5e1fe60b08c9e8e5f060400b82c100de0e940b5806d1a5e3ae43a687b1051e091407480c3003202ac1338339057d1c561ff843f1a7d0e96037806b19fa040c0368d2f1d721d143a38e7b0ea603a401d805f0246128c38a8d3f074e0e9404f887f194e34cc77b8d290e5e024443284311a851c56037802700320f0c210843f013e329a269c4a30245101636984d30ff241d2160c2c1032601ac03781971a2a2e7400b8181023a1c5470585ab080a3e9c0c688668e2b01ac037806d1a06039c01d80d5018611ec2108d1707fe09246878075087e1d1c64c875310710b0600b818101ce00ec06a80d1018601bc01182c108f61b6c210871511362274388855b0abe154421d8163193e218c44c88b307fe0e9446687551072331a466c0e7007601bc035805f0e9201d468b88cb9d42040c41d82230e6922ce06980d100de01ac6608d0f1a4a20e40818f790eaa370c7509026913b0474037806b0d921c346258b9d17922e3c0c6810302e6347c1d5889c9137035406186db08f601bc21f84410e2221c65e483ff17ad1c5606a80c308f6005c037818100da1c54658843f1afa0ffc6c2471580d601bc0368d0302062ecc06a80c308f6108436d80e7007605cc41c8d1f0eaa1d5c2518ea11e4a1e344178d83038a131428f83750aca1c4443e855f11350b0600b81810e2a1e2c43882c10e92039c01d806f00da01ac4598d031766040c79288cb1b0522ce16080e7023a03540618eb91e0e22cc4658867119a156479b48cd81a6030c0378b1508e210fc16b8d9e919716cc8c648b380de00640129043175921c60c0811d206e101443348198032)) (q (ReplayFast.packedGroup 6 0x1048234259852e096242cc0eb10b1290622784129357112c42a48538346214a424c299109120fe01c883e858306c416048df8362219241cc0411071237632c913291b7069c0a448d98dd6448a46ac2b12185234e1a38e5091a306dc7be48cf822240a2465c1ab1fa5230e32d88c2919303cc7c3482981c220a245fc65520fd13460d884d091570aa46fd48a98be61cc244ec469055a037244dc46509b2415a44cc7030e02182c30482af05f2119426c90570bca225e0f78234912b44c4742489386b24572448c61b040e429a447c2a304751f3e3e78001001e3682446c1ef047122262e086550bc52216866864a91071a7486786fc90ff03a4398487d86f2432a43cc38907b521d607980b090db09a47b54731a09e1cc2433c469036e1c942cc486383da454242fc5872139213e197832d124d206602b81308beb17d46548d208f87155425f453d8c5614f2397c6f10b7e182238ec71d0c3a18dc523471d949618845af46ff98422fb4607904b18011b6e29e8b5b0c6e291229ec6390c6a297227cc3ad07562902268c1190a79133e03480ed1c3d101e3bb813c83cb03b4819404b8096079210bc1f1042d0f4e248854487a31b1478883a58b9600d2169c38f1c0503d607a8f488583118429f8598845308a416089b3041226ea160c205040e2732114c9a31356082c4d2422581f6076c0f182d305b6088e2ac8f1281ab042417b814680e70a8c11b405f8da216f48a486f8803317cc8b5401780d6005c00c805f00e60fdc1fc8d1880e701ac0348c0b07ea303a02fc05f0032005c06a83f307f201cc46a887900d610ec68840d580be0354061847b003201ac034805f002e1b6c111843b109d088e034806b16fe1c420c0c17310c5017e00c801700be0fcc1fc80730b6601ac388917f1a2101ce0358c4b1735017e03580690032005c5bf901922fe2eea00cc229003220642db86cb0d8e149a00cc1810032217c00b83f907e601cc1148103023a0354061806d00be088c160848108f613148cd852706ea35046c081a108a2039c1e88e9f1b460a7434f8dd48447060400c801707f20fcc0398229020601b402f859f0b5a16cc6a0819301ce08946bf83d104461cba112c59f0302006400b83f907e608a427d8103023a114426683cf111208943bd851b110a202c44a84cf0ad900660398229002e06041d282c10032149c1ba83d30ac62e5a00cc11d01a2030c03480230032123c261855d0ab6153c0ee886702c602b45ef43d380d2146467988850db622442f0888f0756186463042c1858214921d2c0730452005c03483a5112a146c44485ad099a317c1f88c72874b01cc11484fb002e060408e806f00da1bd467783a5111245f429184cd09a2155426186f70d761afc42588430c261cf46f586670e32225c33e887c874b08a427d807319de1bf442587db0302047488b8885080e0e9c1d58883111e1b243309018844319843648df280e708a400b822100e6147428c82c185820dd2039c0730452088437f83d3074213ec00b806f00d6009c00c83c7110a45dc8be851b111a0dd42b184f9090a12ac3f788110b5108861d282291896149c5f98220874b22541e9822909f621d444687c3074a21321e9c3a1045213ec0c08103023a064c1e9859f0e3a149429388950f86131425a8845109604e440e87db1c4e1d2c43f9087111e18bc203803b01ce01d4894886d0cca403a43fc3d30b3e235238ec3d30b3e312c1148017004e00641ba84cd111214641e18bf30b4d0f4e1148073002e009c00c888d07a61bfc28d851d182e45f21e9c181111a064c1d0822909f6040c00b80270032225443a83c70a46221426281390ef6202c43f871d0df611441e9856c90ff1b34368917711211c761148181112a21d429184c5110a217c0c983a109f6040c00b806f00da1bec422884b10861fbc3ed8deb10fe225c38e87190cce114c14f860d1d3e224407385ed080d21fe037806b0dd615f427c8485095521d643a822909f6005c0c0811d00de01b488b8225077245f426684d1111e183431786670dee212c421873d1bd61c6444b8d3110fb1a644494875845213ec00b8181023a01bc036802700320f0c1e28f2d0a3a08948be8895099a134430691770cce1ba444b87438e861c62438c1e91b9521ae2d685290b29219629f81629077064c0758e9e8ff3084c2f3473f85da2c72397c19302061cbc750878b038a05cc66142238b3e064c07380d301860064111872f1d42389c3c5874b038a0724783816b06de02b4055847105b62ee47c68d548e5f0f3c6e942239896088a38ac4c5105d0f460c980e702063ae4122828f0e8a1d243b88e8f105e0f541e8905e899f1bf41e9c4890e7d09f625086c4845309f400b83f907e60fdc6e88017045209f41e984cf07ee0fcc8d2917f1c1517d60b9816d1941133e00b83f707e646946e7917f044108a600b822907a7158c2668ee4845308a41ba88948453005c11483d304fa0354061847b07ee2fbc21d84810d2a10841fc806d004e00646c4887511b617d446483c687a7158c26690c911a108a606a80c308f6108400b827d07ee0fcc8d2818107f20474036805f0dfa213440a88bf1b12233c1118de11992112c1c682290b510e9640a85a884fb060413e801709960e94037806b111213c42b185b107a50e96265811d00de01ac44484f10ac6) (ReplayFast.packedGroup 6 0x1a242f086c9004e0ed41c98fa78cb23e9c23c8e0b1f35028e2078ee501453eae2af902e9f4f11e423e80c517b138966f781849bfb230413b82110c8a098c13085c10cb21a4c06c84691c4a17841c983b71bfa3e6e2a985429bfb37bc6fe80d9019204bc0f181849bfb37bc2ac90c5031523062e086c90cb2193c23185e1072222f4671841e917b19646fe48bb80d636bc6bb8d0d05de22ec45e834511813e1e6f78f868f4307b43d04c6b8ace37225f5c6c912bd2f660e780dd014a2f62592c49f0a892b7656e8c6b164a18dc7cd4add9f4e2b7431b8beb14213e9e56d832d15c53e6e19a8f91865e28b27c5c24704a230ba7c3d0c503093e06364896090b7216c8c54b639da61e1a4b0c65912bf1564388495d92be257427f8960932326444c349199236143448c497b8a1a25ea59ecb3d0a1a14045a24b3d96c6141c59e442f885e1c427bec6ef0c1526464ba84ff13212a9e3178629154d3dee06380c506d53de619383149b0718bc318862914912a766c18a9c9eb31bc43054f37863a1c0a00dc01b025e351257dc33b15f53cb619d8a0a9e3703242ce4f13875218cc8944ef7a0c61c9a775c47308d6037225fc55d097d28967218384874b1bbc36285c9074927ee19a833b13f52836512833b14192c1619d8b049dcf19f48a38fcb0d453b963e287509db334cc06e4eb988b61652419d121106539f605f87ff0ad92c4619d8b1096330c748bd4a038412280a3fbc5090fed1f763ee882295832b0419d8b189cd7157c68c4d83866a360a54eca9d15c5262e2b38569131539461038900953b0cec54e4e4f903e1a72626d13b189917de11385f69c9b11842ca4e3980de3e02401c80321a92a661d58ae694732a641038a389c3f0eb43ce8dfb98c6176a6f6c2b122b137862f0805b042537366e689669b9f373c4b64ddf9bda1bea6ecc0d908f522662df88989baf40b42ca872c946f04540a542bb85760ae451b469b85721a6a6eac4990d89374e15c88829ba339ec3e64dcf89fe26326e6c50312f5372e28490791c6d1c2638187090dca14826e4c3a70a12393c3ce480390061fc43ce4dc5874e38da6e1c4971a4936c642588250bed36a62b185a29b4f199c3934da5856208d26d1c5bf0bc934ae32d919c8bd3196c2f44b679c721bea5b2c6c90b7e42d2297c4890a5d2a7e285850d12d929fe54f8a7e96a70ae4695499b933625d42848986969311842cd4b3f967e2d246be8986967f2cfc6d18b52967f2d945b38507167d368e280850d168d2db61f2860c96a72d4c27f8b6c96431b3c36a86d1164136862878928958f1b543698ac69b3f24a4281892e9b27284419b89f69b0729f419b8ae281e30a8407882d69aff35fc6c0c6350c6e284a6bfca210c762bba6bec5050a1e25a26aac96d0a0e26326a2c0952019350e06d80c905ad34fe3338c429a77048c73e81c49a6f1b2488d4d358c6a1bf2699c1d3070534be2b5918a9a57434476f4d298cd2187434c4d258c1e182c690c46707c914ce0a8853293a312344e84d1f8cc237f2055c0510155346632e8f9c9a2f199c3514d15868e3b62572c20b0412281253fca7f15c9172e37885cb0d89344e3178a349407082c5014d0f8dde1b1252bc20514ad0f4637883d09a07153c248805b00ae130a1cfc65b073d33f688f882299f7082c10489fa93770cf44dd4cf386762af254fc335153d33be1d6908c953f0cec54f4a7f866e29fa664c4cd1921331e53a833f138d33162b48718939b0cfc4e64cc38d761caa660c5bd0da239aa565c6d1159532c62858b0c99532054653c5690b453286372870099331b843934c758da231d21cfc03300420e7a4dcc33b137126ee19d89ba8ff31aec2a2439f873e0e443fc45e78786179a64bc0530159305e8468c1691d70cd44754c758c2e1be2639c3ad1c6931c628386f6912b225427849eb8c76188c52c49d18ad614b21ddc9eb13a1049e2ad83bb024d31b681185b898d70cd4591c32f164531a60eb8bd8964b0cbc5924c658a16319437e4add95ba0cb457242eb82a2062216fc2df05d52ea61938ba898cf00c4010812e98cb157c422884d0fde20548384c638fea208a60dc6e90c25216e60d885a98bf1afc35c84ee98bb18d437b4c5b81fa12024f5c33d066a27aa4e8c9d106722b92629c8450df1313e42286fc988716fc6214c4d906a1a62625c6d70cd21c62623c0ff05b5310e3718608987b047c47e4c3789361b1261ac6311eb12c9619a8b24986706bc0e6818898530b2c14444838b52120c37e4c1f8d6a1c4260ec3ab1c6d306e4238ede9833069406e4c17908a44f2609c8450ded2fa64ed8be898230c8c1c04c0f95b60ccc4e74c0b8dc21caa604c10b02612d26284850b09fa2d22603c50909fa25a2602c32f11d107860d281e097f70cbc19e89de97f3271c1998ad493b70cd419e832f13b52fce56c833313992fa65f48bef86720cb44df4beb865a283a5e0c31f17812fa64e08333159d2f7e0738dcc97b315648a54bd581c63eda5ddc1971dcd1e860cd87a080bf185c02f418181d606025dcc70b20a12ece6958d36975b022c8ad4ba7875244d25d1c06521cd2e7607381c490830684420475985363baa308c28d0eb1133e04984ce814304143084043808602825ccc19d22ad2e5e2a89136971f1b2c8a14b8788a643ba5c2c2a521c52dfe0d590f696fb)))) (q (q (q (ReplayFast.packedGroup 6 0x1922764c4751d91463602d8b2ea30f161c7d351838be617bc6db487f851e21fa174c81d0fde176c17484b09d47069404a80fd1d453c660308f189fa300ec082816d01ce05647e88076a2ff11448b6517d81f201a40db8f4ca2f30e5c85f85c707d945de04b82a901b945ae225838d07ad3fce1fe84231fe507fe13281ff0c912e762d081971739459e08888de8ed700ec3b54f9983423e628adc0f90b5a36728abc0f308ae10c40568021083d45462e0864aa29719dc32543d38a9e0f4a3ecc7ef0fb1452606880c32305451e0748078a287102432442f185c20bc2867d0cf0df145066b784cd1ae944f632f82cd0d4544ee360831896a718dc5a951378c0a3f7a0c0c0410301353e3298d4e9f5702a47d544cf836e133a89ac33517dd010e0728042972f195c5cb4b7d81c62df2843c54d210d2c962a98b24873f198c1cf509b8a9e426a899c10911b523662aa88d89d070a7c74151158122445274dc0631d3540f60ca903c91331b8c44c51238326417a890c7970e9601d4002822ca1db0234876511f85960b1406e511b80b238cc09550f78dc21c9c1598c0aa1df20742ed50e78dd21a4439450e39dce38ea86fc6670d31435e02c83c28d0703f476a41d58d06075286ac2a721bd43361ae835b01b9378e0ec8382985302946144ddb8c9622ac3094c6f9bc6376c1fc8c6ea1973edc81350c98d761af408d50b581da02ba814c5c3076e1782460c55311813f463bf87469f3714344b446038c061b127c3c1d7206d38961a2893e86d306dc1b448c19f3615242c281b101b917a622b847a88331bc430740279fa2009a1cfc5c5041e178a013d0290cb61b24013871085e706340c4810b2189009e179839f1182154c2ac85e9216a009c20c80311f0d17a62f48e33164638948b080269c4b03648b38e24a18737642cc50b58aa62cac0134dd58de63752013c027117d42a61968a6ca10f15d484e4d8b865e2cb26a7c6750c9530de3778c36996b362c65a8d4e965f0264597507f9f6e41ca83cc42b2125370e35d8dc2a0eb18347be8e22964b057c5925073892e45025b6cf7d16d941c615082a70c95413e2e0865b233a19d486d864a873f0e7c69b4de1854209921cfc55f0aba154c6f0839ea09306b40a4500d8b82178c8068cd580b6178217ec65b19a90bce32d86c912be196c364900b0cb61b24388855f05e6074c17e847a9bc3412417e904e8bcf1b040f98de085fb19e422b88be85e7157c32d86c90bce0b347e483830b820c8c17e82f321061b127ecc0c71fb1416e0d78dee8bcf179c82890c50bce41442af8553118206146f78dd9818a3762828c02f20b5179e32d86c90bce1c42597c39100692cae22b841e8bcf157c2a988c10cb640cc1cfc39f0bcd2c9e5938b2b0a1a2cba593c50b164d179e2f388be9da30cc476845e78cb61704811801f0066179a1cfc65b073e170482885e7083e007c06d8264a0c7002c40b505f820604e2828c5c10cb6192c3278679209f0e7c20f5033859a0a226c8c3231f910e761ce841e9b1f014c84a431586da0e0a188c315062206cc0a44c3b9b1e30ec1f98d909e37031478d4b499692152251fc6c919c523068198053147e230432d82130b8a1782824c5c10cb622fc32781f12045411e20e88bea0870cac4824a3f8cb61b244af80a9014a196c51f9033918217a27eac49b023537f60ae8544947f09e47ea4a2d8de23edc3624a2b807601da514ca2b14660d0c51f4a27945a289c5144d7d9bfa309c8bc8d4a9aab35f46aa4b278a1e2c9a817c315022a1b12814c55f1a6d409e3798c369183230479e50238c9e19ec132500d8b82193c77a85e29f6f0b8c8064f3d80aa3cf27d3c4971f3537f67d38dfc9183196c7db82770bba2304325500d85ca00d26cec45b08f535ee6ce8c59048a35ea516c347069a28b27efc2b1046d3f5e4b3850b12d93f5623d845d0d45377e3678dde8e871b3c3a14ccb80ca332a7e9c6a709553ede7db8fd18aba34da7dbc0550152196c1e185c30bc53e9e125823f185d3e4662a8d9b048a35da7c5c6f309360b9436240278cb21b2480586590d92009c4af8679118217042f085e304ee38cc7c3c47b018a03f47c3485b8ac6216a38dc8670b32164c0da871a9b9b44c437986c30621301e2868b28932b24c42b5892e804f170432c80270bc526361a1895a9317262c4ca856b1319265e6038dcc9327265c2b289929bfb35948bc8c3e9b770b9c78847cf80ce1f3a591c059025d22962ac8f9c8147043408786c4804f19642e085e1004e00c410888a501462b7632c8f9c81472b7405148bb964618dc7c840a3804e00c401188c104ee08441318261012e170436486591176028c17286e70d8a04640878495030a062c2ac855f22ce1a4c1e18ce881470c7405148bb864e028e22e80a2913f0b9418840a3804e008c460827721b61914130809702d61b241338693113e1aec3008dbb197e366c6db80e508960e3405184211f4d227e13385c11182098413190db04ee009c3498101006205ac364889f06ca08d465f8d9b1a4a36bc6bb80e5098a126c362810d0226435c686809d05de41248a6489f85ca2d9408c8115021e0c4c0c281a906d1009e46090db0422098c04b8dfd004e00d4034806d01a245dc83986e30de20c7c45d889f07273e2c6b28249187d009e32c85c11182025c13086451bfa) (ReplayFast.packedGroup 6 0x11046ce490794be186452640cf862a194c1ba86c71c1638843808c2d0e22148426d84d50e06116c8c0869f01fe36742a8842d019e16648f986491f96035c5fb8ca2862b0dd432986c71c1638843808c2d0e22148473c83150d4644f407f82c91b3a10b40ff864c862b194c3638e0b0e22116c33d869f120e16242a88eff0629241e70388670705238e3638e0b08b6468473590c28383242c48381c111c5328e36083190639300638085ad0e0630b433d867517ee13542904bf78d8e47825facbf717ea30041228ce0985732e48258d06984b412c6824c23822e05825faccdd048e2fd2126cc2b049a328c6118c2b049a328c612509391de13fc4785023942233ec51d4c2d86ea194c811845b0e02336428c90930b2637640d891f6849b30ac126824f048630b2611c247184547be32990710cf61a8a710c6e50d76116c710859b1bb206c48d950238d8e1c445f885551c41017632986c70e22468429a812d2046017436085cd0b9e046c01a51d7863a44ee89d90238ca61b1c36282e32045424e28e85190b353f3684983c0886710cc29a91d69f53194c7ce437599e2329433b91ef1932158c2d6837499a3026404b8fa8895b121c28084ac8beb17d466848878126025c7e6401b8052221c00d4cdd8492094466e5205846a182a7f1c6bd0d8218226a4c093012e3f8a651c24904a2093c6a44c9f993e328a622cc450be230b2885cc7d0ba63222845c59b0a9315342a44fad82de0712067c0cf01961664470859c9dbb1ba42e38edc9f3719842f04f858b7e481276cc65f1f39314e1628eea95cb198c8454a57812e02647d64a438b0e3e1220ac4150c91267e08181a1027126768e08f7c92f314fc70d497594362c2c1038a7692c72b9452b8ab892431f2c3fd44a592ea1294363893b0d96261c08f88fb095204744cd86c712761b244cf891304121b1c364899f1276176c19a833b1046258c49087eb03ae3e1c58a809b085225e2252c6cb094a2606496850d1251129636584a50e1925be88f8ed88e1b0cbc4a544a59f36143425284a912de290c4ba8c530e1925be36486cb130214344b7470d89f626743658fd70e1a25da629c6cf05d2314a7a0cf4122d5294e21880f308ae11f2386c70d1fea3c2c88582b314a61a0a90cc1d70b71485e3a98838a42b1d1403a4d458b3e11fa61ac43f20a92da60cf905e9683163c8024a558d921b2c7984a538d621ad40d581a709e5266628589989487047438686cb1485267635886b500d601bc27a4975933a25d4529850d1211294e4ba86c7122525d652986310c661b1c4ba4a53933a1b243638a530a1a267a529c6c912dd290e6a28868933b1b2436386cb133a290c5b4863b1681290e36386cb0c6218cc5a1499d8d921b1c3658a5314aa18bc52149938b7a1b4461a498b9316264c4ce52138cb2171c32552118ab6466a2fbc6df0bed47be329867723de1a8a907d1af111e1a8a906cd771a1a0bbc6d7520b8216237a904c0a50511481e204903ea0171b2c8055205a382184a901c4d91c4545661579158a11b42346094edd8d0e182210fc21f1db948063318e64a3ff1a1c4494e4b8cc6178a44cce4b113232628fec55b077212f2865d0cb0069438e32d90e2a1ab11a486a4e4f9c9e176a2c8c6eb0b221caa3a0c34d0daa189417887411dbd305e1d3862f182d353637486870c15312624b839c85e3089c1784c2b9a9a31246154d4d9a9a09141208d569a9b35341258d68a3f7280415e8ab2a3f30184074828d017d3c168e9824b1e0947de24891b297e31b2c5f851ef99323f2c72550b58ace462a69dc103032634ea723c0492169353e71a84871c8d326e2e38d4e96f747bc5bd8c9aa3eb042c0878544a3e719d481f51f1812e0ab434151ef82e6326a8f6c29b045d22a622988a8a19f132c891501386fa404a6a9cd531abe366c11f8d769aa7354c12682431ac9354e6a982471a95346e866872a99b70ea42ea4cd98a3a1c02669c1b5239616741aa915c9947328c6454cd1991e334c0b78cda994733640b78cd09937328c0b68c9a96f705c468d46218c3a188452e8a670c2a298a5bbd0cf0d3918765bb8b7b14b6187452c4b7b8c2e18a45304b778c4a18c431b8b708c432dec5bb862116e52dee30d862d16f547ae3198b76a3d3091465951d3807a474a8f3c25100f9479601e8076a3c7091489051e1847608dc18081f8a3bf00e404e51dd820e04e2807c555201d476e0838158a3b306bc80f51d788c2458267bc3f707f233da8eac395078907f60fe8e3e9e0b3c1415f51d3849601d28e8c4cb0a21473e01c8076a39b031406c847ca39300748e451cb836a05323cfcc8318fa1e7c64051c980620f12777cc8718ee31e463f8eef190136ee01980311b753cfe0c98f3f026d471e14682c2a38b196445251c3926624bc2b4893ca38307dc1548234a093044482451bf88be0e5c1f651bda0c20f648ddc00f002a3b1a790c965133a070447e4e0f854e3c8470751b988aa168a8a8c65522a146de22a8672a36b197c14151b3882e41628d8c54d0af215120a5c109029546be158823aa35b06cc0a645778aee115c2a14e3d856a1a7210dc05b1c7a086a8d5c6e50a321c028d4c233042546962e483e10c1d46862a98f9ca33f118420f48078d861af4279456d8ada05643bf8806a337195c7ce51998b8e182a8c8c4570cf2)) (q (ReplayFast.packedGroup 6 0x3fc22e8f2a9b5b4704640440f8716103a683c3ff1a0b0f9c1c78c8899ff22d42f885ef19163e0c64a4ce18bd60aa4640808f0546320c1588c9500c60a2c87e881710121e1c67086710d2e324a670c0db01ae1c4c38b8c910b36167c2d88c7b06e2072266ec19f00c60bbc6668eb51d823b140088230999b002c0068dac973f023c0f6887122e231f41228b9e99930a2c15182a518fe321c0f682ef196708c43bb9154995b325406d80c708a611546458c9107c2171c64d88850aea1202651ce1117b931160c98195187b31dc1848c86985730ac07c8bdc985718146458c9301be00f41fc824f00f21d1476980ff2166320a468c37711a12f2614682691eba3c12268c4c5099a2f220b2c4d1171607dc4558659185623546f3903f0e22454c2af816498572e2c6154c2d9fda3212615d1070de20c0c2ff86c4984b3aac63e40f7802208b2034c06901ee0372610c3f70b5a323a601c16b02c130060ca8291102d2fde04782971d692fb6147829519063ce46404be588ba1c942d6859a97c70e6c7014bdb9e2242da5e9c06d1716474c03a8c7d006e07bc01f80351e2232225e7cc85179b0bfc63b4bcb836a05225e4c14f18ed2f1e7e38cc8916311444588c90978b0df46424bc185fe32125dfc89718f92ef68e08bb985f232125dbc0650ece3b1c3f3801508252eae04791a6975308fc5d2c24518fa3b3c5ee4ba18be6114c7598ec507b2005400c48b18896323404c917c8cdb1a5c2f78247051e22c4006822d0cda1e6a458c28f00ca3b1c73781e703da099c71f8c80859f17bc45882ce973f3aac5ee48b1800200344584b9b9e4e31da5cac87d19092e4e0d9814d028e136c00e8c8f07ee2e460408bdc971b1c941b6487d831e2e3463d8f6d0222053463c819b190e0de443e80c706c52e360c888cf18f12dee2f9838908a60f7a567c2791e792a7e052818c9337037422d9004931b266c7eb8a9f0a1e25fa4b2ca5506620cdc56744e796f63332270c4e109ce07e24a1c4d5131a259226ac4d512851cee30290970e752e0e07381c293130cbc546486790ce26225c0c4ed0d89246e0a286f309e5239648d88e5023e2452544c5531bf9295619a833b065e2a22483c84f11c7251419a89248e77194c39d48298656097a39dd13703f6193a381c467226e181401983ec841b083447143bba3023d6a106c20d07751bfe02d83c887770eec13986b30cbe1a7c325466f80a204c229bc05902610eee16686c717510b3e14e82490eb9083616686c7064e08345e1824f12110b1e3638bc0841b2e4410682c717a22f241fc8ecb17050b1e10682cd0d8e398c1938bbf17860fe45c0420d97221acc35886c7058e0b3434f820d063e2ef452a8e09003e4812106c6b30cbe1a7c10682750c95083633782cd10520b1c45a883108b20bb45c8820d05a6388c1f28b8d17960b3c37f8702841b2e4c200818f05da2e4426281450776083409e42cf9726100416388b5106211645c882cf04ce3fe40d783bb041a14dc7488ba08dff09cc5c98401058e1a7c5c886c90d8e1b2c16782cd04ce1cec5e986ff17b51cee3588729007203840458061116a20c40c782ed0d921b2c2278b950e7602fc3b384210f7a1f041e08fa1179a2eac5e285ad049e2f3c7418717120d2e5635b86c7053e2f145e382d309be0c9c8424b9397221b2435986cb0cbe2f441e0869f085619225c8c6c7059a0c9c47183ff1785250622a8e9691c70b3433788298d8e0c9c5c047398d8e0c7c5e14703806600845dc4537807203840c780d90d921b2c1e0838f14aa10841f2805b00b220a4262875520be1d245ca824f00e90eee36486c70d962e7c37f8b9a841b100436386cb059a099c1dd87030a6e2f3429182670ee61d4c39c84010d8e0b3410683bb05da1c0c18f853717791ce636486cb17a20f0429b842110522e4a106ce270e961de440487bf0ee61ce4166826708020eec381827504f214dc5db8bab179a00f40f5824f0d3e136403a820d17a62f3c07386191d062e940d48bc48777389c3a587730ea61b1c0708039013a01d40b5863b07751c0e36486c70d962e345c886ff878211c4293466f859e3d2229bc05514a9110614c866e872719d48cc436980260f5a121c2431abe35dc1208c5484870da41248243184d0da66a5824f185d0c5618a836917ca091c5f14369849209446564315997247a45f640cf87263e4202ec3750ca61b1c61687111c16388438088e30a42136c26c83151196033c3518c01088201745fb8ecb06d105960d8853702c91356712894086d3194c35186750cf61c0c096831d05da1bfc133836909a91bfe5fa8bb318061bfc6108245185530866128cb29807300c124825119fe412c6564c039842091c601904b17c530866228be502e623da5d9cbb3230a30825fbc3750ca60c5447189db226a2842433cc3d1279135618c85e704290da61ba836880bb1b1c32987111c1611041ba8e21019e1a8c33d83150e0230b429084db09aa116c8c088890512219c06080c508ea03e42cc83c10a6e2fdc02e836a97ef194c3638e0b06ea38843808703019e1a8c6008711062a219c22d80c50b3214d42208289185a148426d84d523ad2936765824c90cf194c3638e0b1b3a0dd432986c71c161c442a88e21019e1a8c6008701185a148426a84db10ce1104144842d22760c5479b444181e6) (ReplayFast.packedGroup 6 0x464c643479f816e02f40128c7f031e115464881b5036e2e6c64343a39d1e1dc405e802518fe0e8c2f58e99045a08bc64080110f3e31dc1778c87035206dc63d8c91105e11342628e2319191e7e0da8c91089a1cee3228c8c87471dc405b802518fe063c39d8c87074632440da919318ed1cee0d481b3035e06dc63d8c7721723244417844d098a46fc64643a3889a0a0684b8c8c83f303ac0748c7b01ea2f720a0c18f036606bc0db8c7721720e8c64840d185263e0a065c0e923a5021e03d83ff07f201fe6448e09191500ae0d381a5115a31da012c02500562f745e0807e8057021c01281a718f6039c03081b5192206b463c81b3190e00ac0c780c501ae01d43a2874d0e923b4c3d880cb046a47040f381ef190231f44368bf704b2320c22a826705ae1a7c64a40cb97820092043c02501ae03440658b8b007a00fc63e8c8903de08dc11a86f1060e05045ed4025805631dc1408c95010e2f74012879f03f11c0e5dc8c86804b31dc015818f17ba07e40738025191e242c09e8e270e9601f42008c92850300ac39d80c5003e38441408c77004a1c0c647428183de07dc640802b018a31ec0d281a918f2321c642832b2026320463e8c83050209a44fc41f998f606a464381ab1922069463c802b01ae07e411b82350e7617ac1768c951d22115414f87791eba1efc40480e9128107e663d81a9190e069463c802b03ee410c640402597ba00ac0738e0f192a1cec0f78c7d007a01d43a2877103f2063c0d78025217204e2707cbdd01ce00ac0c78e830f3e383c0008003007a3a6c63e829305323dae64190db1901383e015879f01ce063c70780750016440a707c0610056063c073879f1e1a3a5463c829f035e321a485cc8f099232444858c9280ff035c11a80c500fd00ae0438c9317ba031406b824f04a231f46428c83112e43ec17f82f918ee00ac63d837d21e60b6c1398c9a8e77035c11b8c93226e322c11a82ed0bd6063c062873b17ba0fe44858c9108a22f0463b84cd105238a409e490b836a06dc0d58c77005631ea39dcc931c22398c0268da322162432381cbdd031e07bc63e803d1ed61c0c64381a9036606bc0db8c7b18ee42e464880e7099201d474081388e072f740f78f6b03ee32043818c7b034a410c63c470383ee320414b834117ba07bc7b5808f18fa00f4030818f01ce01d474a874b0e9a1e343d8886d19061c0c6488c93036a00ac63b4703831e168448584511916072430287030e760dbc7fa8e0e9ed731f41278c929e73021c5ee4f37898e45fc2b887ff0fa13c1664585eb07d53a0e2298455089e322c6489203191925067418c82905313341ee479f85da031406b8235238207bc6408c7d011e0a643cf894100fe2f723cfc2ed01ae08d400f80c51c2207e60158c92820f003c64083df0bd6441a015cbdd01ce321c0c780d701a2032c5c5802b192a1e7c414824f18fa32140f78897220207e418082f505da17ac2fe8c8b0d8a0fe40838c91036231e485c8e91220a1dec7138c890faa1d2c5ed8077093e001c1ec844b217920a63cf802b192a2f740738c87031e035c0308f0505da399c63e803d235e08d48e080750c0a079c64087450e92322c14b8bf71da6114464881b1105231e2782c02b192a2f74073818f1e0a31f401e8f0d00ea31e43a281b10ee2324409e84c5099a1c0c6454f05805632545ee80e7190e07e464583f9020e01f4648874503623a5e3b888ad9d2231e23cfc02b192a2f740738c87031e036406b8c8305220dc412887ad05da07ec75687130f7e1ec48228f6b0586099c34a88ab0d263204302832b19161e7c63c8107036232423d6cbdd04a2321c1b8829101ce225c63e803d1e0a09a46408df11bce322c2f586451a3a3232015cbdd01ce321c0c780d71e7200ac63c81b119221c5c4568c830d2e09440fd885905da1eb444b874923a631f2456cbdd01ce00ac63c81b11922115479c8c87031e035c06880cb00c22e2c456824f18fa32140f78897020e4404176830105ea322c2ff86c502322f6c6448f01220a418c3a248ad9922115445682ed1cce31f474b8e73a382023c64048ad990e324438b84550cce039c0c78ead0f7e202474185eb0e5a44044568e9718f907ee073837104a239cc1a841f981ae181487d410781ce063c06280d707f2133422887cf053e0a4414b8c951906320434f827305ad00ae79c818f17ba02340158c8b0bda114c1fc87371eba093c0f78c7c805706ec09a81510372023479c80d90cce2f745c58107006607ec0f781f709c231f41f6824f0c0e3a5c0fc844f00563232083c1071e72035c5ee8f5d089e32347b68f369f071a5c1614f6d872e063c06c80d701a222d45ee8b8b112e0bb48828c8900b638245978fb70bfe409c1f24f5d820e02340c780d70ec13ce606b8bdd016a0a6414f82931902321c64181f7036606bc63b8c7921b63cde63e803d049e3c34793c2ed046933fe030829d0bde30ae7638bc7902e001490a47c180de22d406e90c105160abc1528c8118fe320c0f68cff045a1e6c3e08fb2928306a40db8c7b12823242015c53b110900960fb8c8103de31f401580251e4e18146158bc719153c9e26280331cde322c26684cb1922323c0db8be49cdf119c1f64e6b851a389607f8c82977b22d46fe8c871c422ef46404dfd85220a7c6fe4e21851a0a646fecc83192a))) (q (q (ReplayFast.packedGroup 6 0x4540348c8710fa323430585eb202e2154645487d8c820c34362485586f600a401180250586037406f8069190e181c63f811118f20a542258855192221f40c88b4f81fa31ea43ec08d1d3a46f41768b9290ab02340ce87a19e3e3a72305c0290046009416180dd01be01a4643860718fe01940888c79011a0454089829500622e2c38987210e4a1b14648819d0c823234226852b017e1d9c3ff87e70ae613142a5c5c7082639bc1c68c8a86f701a4643860706f631fa186c721061a0db21bdcba9190a3f9c64142c3858601a4643860718fe044463c8115004a08c464a845908b6115c6458c910a9632342f9852b0f422f7407480e7190631ec1bd8ebf191e0fdc3058b4e8f4303d463d80eb1e96320a208c24919250b0e0348c870586321417d887c8587115c0888c79011a0a54224860718fe01943b387e7037e3234224808d052a01943b387e7117e0b0c295845b19210b0e2248031003a104c208838b08420f1464441bf8892119c2348463191632441618c8c80d3181c63f8065022231e40468295033606fc11880690892119c23484630ece322c6488c8d0fce0b0e295885480d306fc118811118f2066c3038c7f011a04540898295005200945c582c30bd6405c6458c9300d238b464087a10c8a324464684510a562eda716c29503da0cac74c8b878f262e0675b825e80d300941238249190601a45ee47a18c86191434386c50dde422c5c342c38052008c01280dd037e08c40888c790c0e31fc08a811300621ebc1618b8119190b0e01881bf058615bc6458231022231e404682950336181c63f8065022604540148023004a03743d787670fce0e3403280251716104c2948b870d8a190c3d04b878e3e13ac2ce42c3837e08c40888c79011a0a540cd860718fe01940188113022a00a4011802501ba1ebc3b387e705861e0c0808b8b19222e1c646852b17320cac64086430d8a104c1c68c8b09da39ba5c3cc791703019432287a18f4232023d7cb8b0f5e3244228844d19163234415ce6f0c822e023d7c025171615bc64587af089632323d7cb8708ee190433b86c509d6166a2b7c4e91cdd0b0e0188113022a06fc0888c790336023414a860718fe019411880bf0052008c012844901ba20ac64887af0f2e2e2c07e8f4f01f231ec6418bdd06e2091416186950ade322c2258c8d170e17ac74c864519012e1e34986410e3e1b122b7cb8b0add20ae5c58451191615be80b91688463008c014802501be3b520dfc11118f2066c3038c7f052a04040118029004a325411880df01ba116422d8c8b192217cc38b81bf105646da0dfc45b1922115c646852b016e1e0c3ff81590ade05ac2cf81bf1c5a31ea118cc95022231e40cd860718fe019404682951c523db475a8eb3046213141f48c8b16f62e1c6448e6317ba3e461fc8c9287d300c48034231822231e404682950336181c63f80651eda1d944048031046232447c885f307d2322a7c8c717052a46da118cf6d00623ff464591cb0c0e31fc2f98065022231e4046829503361d9473b82ed10c608c474e8c8103d22ea463e90db19053db6089811108aa114c2278c911916323471891be9c53009471486ef0de20532714c11502262e2c2e386c497db044c088803108aa114c6488c8b1c62380a303cbc11c5117fe2ff86070d892e565c58603192a114c2f5808d19260fe45ca8736852b0a2c0178bed052a08d2381c0ff01f2320c5ee83f923cd0a567b68c950e06322c5f68101005200945c582ed05ca3e442f585fd0d0e1a243019027022a127c63b859d192221046468645052a32027c8cbed05163e0e01782369edb2fb4145802f046a0a7c7c18c868e072fb47b6870305ca2fb40188b8b053e0a5c64a8c810c0a190c8138e6e9ea3008c01480f91ea13e0e5dc8bec9edb2fb41458e29805e08d2710c13f1c5245aa301c5fd0c052fb60118c7f053a3254012845d17d90a56710829518fd3dae39386b90c913d76389836c9eaf32641924f39834621f417d8c869e0f00940a44cb3853a13342f98cb29c1f114c2278c8b191a02644184dfd854e075406e82db08d239620fdc71318f6064c17680c11906009464282f9190e37f40fd8c9299ff064c08080032172300c7794941848a451a456c2a71da91e7e7678c7c8eb3039c03b460b879a199c30643d98f363a3c3ea874507b2001c03d44079eae32121d1c29904b50506177840723d9021e73b8862805713141f240259e72324c0128c7f049205040738c7b034e06940d48c7718f2321c177802b0eb21de471380051cee1d2c04385eb23d905061d1802518fe09240c7860b191617c41fc91bd0536321c0a08e8100f9182e3058c8d0122009463f8249115a32441d1818f19fe32543cf8f011e0e01d46448c7d000a38242f58ec722e2242e14a8f6a8f3f02440128c7f00ca063c06c80c50e8a1d2c3a4877d21d61e345d1828f190e320c0d481b3035e1a7c63d8c7718f2120485c852b0b3e056c19681c88c170e5c0128c7f0492036484b8e2b0bd61e7c644803f07fe01e43a28e8f1d3232042e386450c151e7e711909701b203142158dd908fa445c32985c71f990e8e0128c7f0492036406280b70f3e32544568c9108a211346458c8d07460ffc84b8c89085619d423e43a38f3e325405b88ad1922114464583a30e8a01f2456c02518fe063c0da81b718ee) (ReplayFast.packedGroup 6 0xa5401880230052050c63f82ef190e321401580b30342064c0cc8c9118f631e42328379163a2e146408c8303da09141168e8f0e8a01f41f284d90a96324a015c06518ee04ec0a18c7f190a0bbc64383e717ba0d4c1f485eb05da0a5401283ed0056119e7f68c828057019463b83e717ba0fa42f58295020200c40fc82450bfe119c8908e27005517fe0fc835300ca31dc09d82ef190e32543368c9287db0a941558c83190207e41228baa82870f9c5ee835307d204ec176806518ee018c01786051dc2470411a8c951926320c64082af0d2e07e41288c87033e050c87e83430f62471a1f3c01d01010d4e00e8b9106a6112409d82ed005200bc01283e7018e324c128824919063cac63f43e7846a104463f435386a602dc05d844907d217ac0328c77052a0404018807d07ca131409c8e27224231fc3028c9519263a0c2a543538062112408080bb00ca31dc3a28771005700ac09c425f80ca31dc0118029004a3f2c07f8c871e560bbc63f413b88b200745c8825f190600c41f2849b098a0f9c0328c77020204ec26c8c91034204fc71381f90bd6019463b82951716478c63f85ff0c0a045c64a8c7908aa43b209dc25f190607e401883e5191e04ec713874b192610048f3413b80ca31dc08084c50275097e0328c77020200c412f82a3054a0a8463f8c8719020f941f384c50bd645341a7c77710c5097e0148155804a20c20a1c08f00ca31dc14a8101005e00940cf81431906055463f82a304b23a6c7078c950c0a08da12cc2a304ab00bc793415580ca31dc0cf808f00c60a5417782550892119423380bf192232543de8f148287019463b819f011e018c14a81010062050c63c8259191a097c63f82ef07da05543dd8eb5069e0d4c822844d06de1c4c63d8c911196057c70343ed8892119423390fd19220fb464a425f828631e408c811700ca31dc0cf8063005e2e2c2ff825f01b611242328467047a43f46488c9505da0fb63df8f1484bf2e2c0a18c79022e04642ff8f6884b3050c63c8119022e00c45c5845f04b231fc2ff83e684b3117c12ac06518ee067c14a8101006207b417781550f46097a0aacea11d8a04fc7c788628287019463b819f06820954080815102aa056c2948259028631fc5d48eee84b3119422f8c910a5632320a1c08f052a019463b819f00c609540a88259017e389c87e8809006200bc0a18c9507da17ac7d88c9287db019463b819f052a0404018802f07da13142b7cec105870bb411c4143856218140a1425980ca00c4017844904b2235430282e51faa0fb212cc449192a11542278c91191a45e485f86c11c6105560328c77033e09540478063052a00c43c087831d4202fc224806918fe05541f382b1089200c465683e482ab11240328c77020200c40118029004a037407e8f5118f60f9438a8bdc828708f41f682ed098a4552034c7850f7e1e943c08ec503da0bbc12c822b056e3dda032c295020200c45c581110226045463c808d00d20b0c0a18c95054e0acc15682b11906321c6408c7f03f20cac0328e2902aa322c2b78c91105632345cc844d1d1905560348143192a0ac463f8155055a32040f68295003a031c1538c8306f608b4339c5f119250dee1228ca282ab01a40a18c95056231fc0888c790566321c1568c81065607b414a8b86828701a40a18c8305420a8c6408c7f02aa1e4c1bd85eb1d323d2c2088bdc86f701a40a18c83054631fc0888c79054a321c1508c8106560dec64585f312a90dee03480db1ed105560888c7900d2050c64182a5190e0a84640832b054631fc0f682951701050e03480db022a044c018802f1716055463f837b191617fc1f6814304710dee0aa8c7f03f20dec5ee860b190a044463c8113022a0a5401782ff172a08e2305c25119250dee03480c71fd505565d481f9058601a406d811118f202340188155192211541bd8bdd0c0e322c7de81f9018e21c4612460783f217cc438879e86f70b0c032811118f2023414a8eb51d661d9473b802506f6322c2f980191d3a005417683df098a05321bdc2c3022231e4046829500d2036c012837b1f76324c26f854b8802323a1bdc75d1e3217ac186c03f1a090556018815508a63e94645415583f200745c882c300ca044463c808d052a3ad403480db006200940aa8c8b0be62e8474e83f705da3e4c64742c380d2036c063811118f2045414a80230052009405980bb033a06440cd8c9118f6321c7e380f5170a0abc64a8bdd190631fc12282c3191622a41fb83f31842323c6448d9d09b63afc215905919a50b0e01287c11925055627483e480d300a40118025058603745a78155192a2fb40888c7903220c340aa8c950052008c01282c301ba037c3038c7f00ca023414a8765101201a4339430d861a322c16180311f7901a60888c7903220b0c1868c8b00621c4c7de860718fe044463c808d052a00a401180250586037406f837b00d21e84643430d82aa32541bd80290046009416180dd01be01a4643860718fe01940888c79011a0a542f9845301fa31ec0c887651d3a20241768f5d0ce505561bd80290046009416180dd01be01a4643860718fe01940888c79011a0454089829500622e2c305887d191a215418687af0d8a190c1b68c8105da050c0f68f3b0f263b1475b87e11d6a097c0aa854a861b0094034830d190d21565c580250226)) (q (ReplayFast.packedGroup 6 0x3d605f8c910056322c0328c7700c60a54012811b01b60aa415782a31902321c641808f033e07e43b387e7046208e463d80f5098a132c2ca85af191d03d611c8c7b01ea2f740df85eb00ca31dc031811b0546320c0fc82950552320404782af190e067c75a8eb30056322c7c883dc8473046c05f8c910552320404782950546320c0fc806518ee018c1578c87033e1d9c3f38231102e1e1c75a8ea101b6040400e802506e208e44178b90837f02fc648811b0552320404782950546320c0fc806518ee018c1578c87033e1d9c3f38231102e1e1c06d8101005e00940df8c7b06e215bc11cc19f098a16542cf81c88463006463c802b191614a429f89ab191906fe08d82a91902023c14a82a3190607e40328c7700c60abc643819f0ece1f9c06d80bf1922006463c802b191606fc26284cb191e16bc0a88e1b191a14a44d541bf82360a8c64181f900ca31dc1578c87033e0aa4640808f052a0404017856e82a311844bc411b817e3244083801918f200ac645806518ee0a540808023005200bc012904d08b631ec06e819301f22f7408d84c50996323c2d685950a7e32340488760823702fc648801918f200ac645806518ee0a540808e9f0f9e02441f98c8d191214fc7024107804600a401280df1e9902fe017811b18fe041c1578f27023631fc08382af00ca31dc0d0802b1916133400c8c790232045c14a8101005e2e2c7cc877b0faa02fc760808f0122003c6408c8d07be17ac11e864706161b1205fc02f017d041e08d8c7f005e321c0a8810703f2320c15180bf817e17ac11b4107990e041c0158c8b0202019463b81511f321dec3ea8ea1023631fc0d084cd003231e408b8063052a00bc7608bf7001e32041ef82a90bd6056c11e8c9506264214376871711ad041e0158c8b0202019463b81511f321dec3ea8ea1023631fc0d084cd00c60a540df8ec117ee041a0dfc01918f204645c581f919060a8c8f085eb017d054608d8c7f04b2320c0fc82ed00ca31dc0d0802b0ac6006463c8119005e08e411a8d6119c1046e0328c7702360bbc1188c868237046c641802b1916054464a85f3037e019463b81a1099a0a5408080bf199a3b02118c11b190600ac6458151192a17cc0df8563004a0bb464283771eae0daa0dfc02b1916019463b810105420a946408c8705de0d3c7cc415182a2056e04780910e7632020a8c11b19060a9c118806518ee06840158c8b099a0a540808e9e8237007408d8b90827717cc5d48068823707e40328c77034200ac64584cd052a0914039c67300d341848dd83de803301a400c8c95004600a401282a71e52006422e8c9480d3006464a845d190607e40328c7703320a54046806302761d9c405807318fe046c1778c8705da01a400c8c95004a2e34648836d0056322c0328c77099a006464a819900622e2c38985730a5214ac646841f0c7a10b4388413b80ca31dc0398c7f02360bbc64382ed190601a400c8c950056322c0128451171a324208dcc8300d201cc63f802b1916019463b80230052009408d8c870276112445880dd01fa2f744168c7a8277320c08d8c8703f2006464a806518ee0664046802b19160a5408080251d82131426684cb19222f94647411b80d207e400c8c9500e631fc0328c77033202340158c8b00c60a540118029004a046c3af876510a204ec3f087bf098a13342658c811922323c0df80dd0c8a32341c684130a523c6c2ca87130b5e0d441b88c7a8237019463b80230052009422480dd01f203f45ee8ddd18f501a60fc8019192a01cc63f806502a2432463b81990056322c14a8101004a036c15982ad190e3204177832b00d204ec0ad84510a523244346859d1d16126c766401980e631fc0328c77033202340158c8b052a17cc22980190236320c0fc860704aa2f7417783ed190d046e00c80db0056322c0398c7f0be6019463b81990202009415082a51902321c0f68cc906560bbc65984c5099621246488c8f0f261dfc435815a803300ac645807318fe17cc0328c77004a046c00c81f9017e320c1778c2d190d00660158c8b08a601cc63f806518ee06640468063052a1d9473b82c319062ea43038019178e2f72161c06518ee01cc63f8255190a0bbc643811b004a3fb212ac02b1916114c0328c7703320a5404681011d35046e0158c8b08a601cc63f85f300ca31dc0cc808d052a04040118029004a0bb405f8ec11d3a13345d48c911e9e320a05fc02b1916019463b8101004600a401280df01ba116c22b8c9110823232039c02f017e046c0fc80731905046e0a880bf023600bc12a82a9055e0a8c6408c8719060b0c09d4255817e3e0a0a1c45b0b5a165208dc02b1916019463b8023005200bc012844908a6114464a8c9105621a0c7a7823d01ba0b9407c811b17ba127c24d81fb1e3502fe01780bf055e2ee411a40bf817e324a09dc02b1916019463b808d0332040414a8ec10996323c2668c9100c61d943df875f0efe3f3c1958f7702d640f41b78f6518f502fe0a8802b1916019463b80230052009409d82b1046202fc22480dd01fa1c0c07f80f918f61d1464187711d220bb43d640bf80ca00ac0a8813b056208c463b8199011a322c03182950202008c0148025102e02fc3a28e2704aa3e6464884690e06037209dd0c91fc6182435f811a80570f9c5ee83e90bd604ec176806518ee) (q (ReplayFast.packedGroup 6 0x322c22b845b177a323464881071cce31f412a814701e9041e7658bdd071a021c3e887bd01220fe4151802517160bb40f0873701ce03d463d8309020e08920aac2a3116a055211cc8b5004a08f463f81bf0546440463e825904aa08e212ccecb17ba006407380f5080e31ea12acecb17ba0fe401e84490032009468e8079191a1d1423087cb19220f744148bcf09a108f610e8c95116a3b2c5ee8025053a034c79a80dd190202f474c8e8f0e8a08f46458453046108f67658bdd1a0e3b2c5ee830d00f1034e14e88b51d962f7401280db0892034c11882399062322a118c3f90e61034e7658bdd0032009407a80d30fa639dc7da8146843b22d410e422f9d962f74124824f18fe440463e421d804a00aa026c04d1de907ee1498eb483db006478341e9832e31ea0f0c1a1034630f20dfc0251e5d056e5c18c0318f1050662282ed190607e400c80251772321c1b88141190a0bfc18082f518ee2f4c67f91028283321c640809518f20cac45140fb807a037c3ac807918f6092c07d8c82827f09140fc874900f904f663b819f173501fe1fb83fd00fd046e7048c88820f321c1b78efc81eb31dc45a81f91906009403880bd1062322c1fc80e718f6037c07a8ff71d7e324427884cd12d103d60fc8c8301ce2f1463d40bd97ba07e464180b7054e0a8c1508c9518fe32042f782491d3202f464583f907b102f65ee81f919060a8c63f8249054e32542f782a119023a643cb87ff054a321c07a8019004a05240a384c509d20bb4648871710a61e5429480bc81eb31dc0fc8c83054631fc1528c8705de09241538c950bde0a846408e991d1e1d143cb8e270166050409b84c5000601ec1ff82d31911034e01280df116a07e464188ad192a20c406e8c8b08ae021c1c68c8c817f196414440bd9bde31e2043c3f9216101a6012806d22ee32043a687b10e8a1f7c03088b501ba3cac15882af1906325464381f904a21a5c227905d01a20d2c2204065832e43aa015c0ff1159008e63d8bdd016e02ec05e802b00da008c63f8c830d3e32140328c8708222344176879880cb01bc645844b191a02dc05e806d18fe034c061844917160bbc8008c7d05ae09ec3888e0b085a11fa015c8b5004a01941538f4e8047008c012806d005631fa032cc7b17ba320c01180b70176112401280dd00ca31fc0348c8706e202fc17681fb010e167c2d690651e7e072434980030f1618143a48c8b19ee1d62043c2ed18f60dc45ee8023017611240128b8b0b36166404384c518f204f43bc87bf1eee3204321907305ea321205fcbdd00461eb46494087889200945c580870b3501a663d8bdd00ca01a463f4087858232342258c8b0c0a138411b4069804a1c940118bb906d901960118025005720b46ee82ed171a321a011c2b1056631fc6ee8c86803300945c58029004600c40328c770056322c00c8c79022e0464034844908a611442258c951922323429f841f0c821b1438f8e07058231ec77582b1054e0acc63f8c83190e3b2c6ee8bdc80d3006463c806518ee0a5408080230052009405f8c910236021c0348c9502b611a406e80fd1eb631ec41d8c8280d302fc6488087003231e4011821d0056322c07a8c7f0be602fc6488087020e046c0328c77052a008c0148ba900d2064c8268c7a810f046c07a8c7f0056322c0328c77052a06fc04381e1192a17cc66e8c87054a0aac6418c8117523a643cd87d521e22dec6468e051911021e06d811b01ea31fc05f8c910056322c0328c77020202cc0fc8c8304be0a9c150813f192a32043bc85f3010d078608d80f518fe019463b829502020acc1568c871902067c1778f42837f046c07a8c7f017e324400c8c7900ca31dc14a81010a7e323404881bf03c232541598c87033e3c8a0f0c01918f202fc648853f191a14a408d80f518fe00ac64585f321f106fe06d811b017e32440328c77020202cc0fc8c8304be04fc3b987e10461046e07a8c7f017e32440158c8b00ca31dc01284c50996323c08d81f9020e320c06d85ad04be0a9c1508595192a32042f98863232a08c208dc02b1916019463b84cb191e131405f8c91003231e401180290236064c0cf8c7b190e41342d780c701b62dfc70d835b02be078208dc0f518fe00ac645822f190e046c15282ab0566320c6408c95011e07b42f98ba922e1046e262811b02b606fc64a411b80ca31dc07a8c7f02363214176822f190e00ac64584cb191e02fc6488025047207a42338871174907a607a8c7f003231e40328c7700c60a540178bab1d8e32040f48e3f163a31f486d826706de39c46414239898a00942f98238823708bc643802b1916019463b84cb191e131405f8c91004a046c11ccbe5192908be0328c77098a03d463f829502020bbc08d8c9502b63a6a08dc11b01ea31fc05f8c91003231e40158c8b052a008c2f981bf1d3a2ea410ecf5b190506fe0158c8b01ea31fc2f98667017e324400c8c79004600a4012808f012222e46408c8d08c214fc06e8f1b0c8e306a08dc0f518fe02fc648801918f200ac645802501b6046c047809119023234156853f192a167432385f3183622e208dc11b1906031c07a8c7f00ca31dc0318295003a3ad476281bf192a0ab4640837b1e7506fe0158c8b052a17cc5d4822e823703d463f802b1916019463b8063052a0a9c1508c95190217cc047821d10c5) (ReplayFast.packedGroup 6 0x40068c8100e631f40f8807f00f21d1474780bd112e31fa05ec2ef045501fe00380c71d962f74122823518fd01e600380df1d9601d45ee40738016003c63b8c871d962f74125807318fe0bbc45040739ce6002e0058c8680df16bc0a8406b826e3a048e9400b800e3894035808d18f2002c176800f18ee001c7658bdd0032009407e8c7b06e2300c774406b85da003c63b819f000e037c7658bdd00c2205c75a87871d4201a60078c77033e001c7658bdd0032009407e80ff18f6320c748837102b5005e0f78bda802b0914712400f800e03fc0f68ecb17ba320c00b8c7f048a003c64584df09ca13b464780150e8a001c06f80c301823b2c5ee8019171601f48e9807500fe31f401b83e11ca500560f6800f1916137c6478c83002e31fc1478ecb17ba091400380df00d2005403f878d0bd64482034cecb17ba320c00b8c7f027e1e2c00ac80503da003c64584e91922137c6478c83002e31fc1478ecb17ba131400380df00c203f463d81970b4201940e48c8d190a0dbc1b88c8705f63dec389857108aa32543439096801f320c00b8c7f051e3b2c5ee824503da131403487450f963a3c0078673045a00541ed400f80d21d14641801718fe0a3c0f684c51d962f741fb8c8f0ce6136c0078c9080d3006401281471d962f74641801718fe09140f684c5000e037c06180c100322e2c37980691922138c26d8c8f07ee03ec03c8c7d007e03d40fa8bdb191101a61478ecb17ba0914003845100d2065c5a74069800e037c0394017803200945e08146801f11443e5800701be3b2c5ee806107be003c07e81e9102d001e00b8007191601bc05e806918fe0a3c7658bdd048a07e4030802508b201ac64988b501ba0ab4640808f020e3ad45d587490bd6410408d410780d6001c645806f08b2009445a80dd0566041a035cc9300d632340488c95000e322c22c8017017a01a463f828f1d962f7412281f900c2009434b85ef0f82321c083911520ba3a741a387a901a1041e6438459004a067c0d1819518ee324463d8faf09d238542d88e3b0b3501ae0038c8b212e17ac0348007191602f464a806b190e005c63f828f1d962f7412281f91c46131466e8c7709be13a46478c910346324c20082ce81eb0064012814705ee3212035c00719160e5c22c801700de3b2c5ee80bd00d231fc12281f9004a43046408e03212e17ac0838e99173e3224747803f0e8a25041fe8c8f09be480c63b81a11921005e0038c8b00d6005c64a844f0501005e0128007191601bc0358c95089e32347528449017a01a463f828f03f23b2c5ee8245002e04f464390c1195a388a035c06b192202f40348c7f051e07e47658bdd048a005c09e8c87000e322c03788b51f8d01ae05e806918fe0a3c0fc8ecb17ba091400b813d190e001c645806f004a11542268c95191a0acc7524017800e322c0378ecb17ba02f40348c7f048a00640128b8b028e052417684e509be13a46478c9108aa113464a8c8d192622d41cb8ea508020ab46408f3b1d1e1d144a09041006e32247db83d11c11001e00c8025002e02ec003401780d231fc3398ecb17ba02f4122828f03f208c46494007802e3f0400b806b01ea112c2288c8d000e324207ac0bd00d231fc1478ecb17ba09140fc8072800f116c7658bdd004a3a9400383f318420552003c0bd00d231fc1478ecb17ba09140fc88a9192a324c15685f119023a643cd8e8f0faa1d141ed80071281005e05e806918fe0a3c7658bdd048a07e463b8c8501ea17ac00b8c95192622d41fc82311d5e11446468c91004616c409d81bf190e45247e341bf848a0bbc8f687971d1e389c3a2914d0006250209dc5b1098a132c70e8151191e14d40c58f66802f03d42f58ecb17ba02f40348c7f18ee0a3c12281f9004a22a4229813b07ee005c5d584c5099a323c6408c910b5a116c709859b218238ea07ac0bd00d231fc1478ecb17ba09140fc806101ea32542f98453117230aa07acc77017a01a463f828f1d962f741228025192611742f883f9117221fc7578ea7191a324401185b101ea320474c8e8f0e8a41040aacc89085611ea07ac8c723e101a607a82a919020ac464a80bd03f23b2c5ee8c9304a21a5c03487ab18f901a605e80f50562325464986971d962f7412882a900da00640f78069231a32241ff8a491936425c52385ed191501a60f780bd1d962f7407a82a905620a2c06d80cd00da006464680692082322402d8035072a1942083cc9b01a503d603680251d4a323408380f51915041e036802508b2041a07ac06d004a03d4648845b020f22d406e40f580da324c05e8ecb17ba009445a80dd08ba32542f682931d5e321479c81a118ed02f664180bd1925034e215847c817b3b2c5ee8019004a22d405e85eb045e034c63f81bf2202096463e803d08b2322c2f683f9192a01e423184690e8a323464887cb22d632142668bcd09a1034e05e88b5004a17bc2f88c9519160a9c71c40bd9d962f7405e806d19f231fa05ec8b51d962f7400c8025171602f4124824f18fe31f46428f2b1cce07bc18082ff08920bd407a8bdb191211646068c8a817b087464a88b51d962f740128239020e31fc30680d31e6a037464080bd054a023c74c8c871d8a3a3c3a2807d1d962f741ff84011912323c44d8e8317463242083c21d192a22d47658bdd00320094795844902aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ce32a8fe88ae31bac5a0456f8ca647ca2a5c0f3186914d60818f2485cb0b94817450588d21c6a27cc49d1b8513b66988ee686030c044c844e185c6172a26ac62f13d513461c783990985120e22c82ee88cf2d145a885691699030e29f80c288c7015c729444181c63eb2208c19923b9101e13591de81a7115c06943ed835e4302157c0e51d52027211dc2af04750fa61d6850b21190dce1b9848287cf1f746f243df8fe6199c39e869881ab146406a8e5e87bb15a440743db8cbe402a178c6df05e10c26334830887b31b8c6219077233a0ac444b43d18da6142c5b343c588b603142cd4395a15641f21bdd0d10df10de62ac921886d716f42fb435388ba003a1a8c50d182d0d3e37784f48697407c2a34347868e03742c68d1a868f162c7f7432b9182106c06e830d8b122a22185c687207e194432c88aa8227044c173430990661a62180c3010a0e25ea180c9670a0225a217fc9971b9e25fa17dc55b09790bbe2db8efe859f16fc68742c380b212e4719812e855b196c2f142a99ac60cac6b54259857a366a0a3c2590e5503562479081097a01641e28031072a0e3c27784f5036a051c06a8b8e85470cd448a42a18a0a2ff214ec2150432197c77c429589b64122147c32f14610a3658f832f166d0a060c981c484d3064c77941d5a19a16440ea425f8dd21604347872684b30e041bf90d50e5108e6227840e846b08d411c8a5084ab026c1358cb4849f064c5ef423d875a2ba211cca4f046a0e9c522423589f2293a118c8f71306047c49b422f9fa61bea116c67711250136139804c816f14443fd87fd0f961e2c1eb80bb016e0712115c4510b42131c1eb89210a2108967c4872a843b1f343a383d7016e01da0fdc3fd173a3b0c3ac41f9820a1daa0fbc44d218d07b602b8053031507a632f8bf082c7042c0b141e180a202b20dfcf2103be34e20cfc19f0c2a187c522419f948e18ac52c41698c32189c52d41658af62a220adc657231105563588e1682a3164c0db8e3a828320743d986ad0bad04fe2ad8d18827b194c461805b1fd104ee33b8728826f19ec7e14129875a175208dc5c907c21822083c665051103ee1ac8ff481ef00c4010812881eb26644c140d18132118486e4007800e32e46558269196d030e0d88e4c817b0cbc4a440b98d761b0c189407f835a05a203ec2cd06fd01e632f866508f901b632988bf23aa192200bc06d002d01ce24791fc80d7470483a40698a0231ca012c65924260a0c333912a8047196480540198d621c4200ac62f0bb5003e15990e0801b03ac0fd400b89aa250c1a3834d1289001e0038d8d04da355a003c26f04d63542002c69308c6193a001c657207d000600182ed000a31fc00080071cd636b2001c00518fe003c63b8ecb17ba0034000800701be0064012801519060a3414880031902321c6458c9303ee0fe48f3800b1d2e1d12005d0e51c7e37bc2a98a9e800b32140078c771d962f74006800701be002c63e803d00020a6c643828f19060ddc0028019004a0c741768f0d18f243948b78dee80170004147890a800700041488c87051a32041498c95051e31fc5dc8df08003001c00280fd00023b2c0058c8d18f6008c645800f18ee2f740348c7f00061d143b88e8f1c46425c26285eb01ee20ba005c00f18ee3b2c227844d0015000e63d806918fe003c63b8ecb17ba00540038c830002008c64580df00ea01cc0018c891c120b4c2f584c523c6389c417406980d2001c0638bbf1d962f7400a8c8300d2001c06f80c7004a474c3a687b100d632044368bc9190d01ae3a687b10e8a1f7c00a8c8300d200040118c8b000e037c6f38df10bd63254649869701a221641b78c871ef61c4c335406980020bb40348c7f001e31dc0038ecb17ba03f407f8c7b105a320a034c2ed0046322c05d800f18ee001c06f8ecb17ba01a463e80fd01fe31ec641824b00d63ab40a090b90f6207dc6498079226e325203cc00701fe320c07e8c7b0046322c34b845510b232440b28c8680d3001c06380231916324c00281ef1d962f7411b8605192a3a0c64784011211008e0078c77000e3b2c229845101fa002e64a8023192100167658bdd002a182c64140018016000463f80051772001c7658bdd1cd231f41258e24800b01f4002400d81fa001a002c00b000231fc002800f18ee001c06f8ecb17ba018474a8003007a3a6c63e82ed0179001600c80251716023c048808d1902323463c81f71c7e37bc32c85390e210006006800b001e31dc00380df1d962f7400a8c8300d20dbc000874b0e9a01e43c687b118f60afc0c9833f17050006006800701be3b2c5ee807500fa0004002407986f23212034c00d0016003c63b800700d201e4002407d800e003c63b807983262d3a002c015190600340078c77000e037c0648ecb17ba018440b8eb51d2a332c3a28ec5000a131403e822d07aa3c12034c00f18ee001c06f8ecb17ba023c04680b9190231e439f8798802b03fc003400d800e3b2c00a8bdc8017001c712800b1d962f74006824b048a01fc63e81ef18fd003600380df1d962f74030800f18ee321c0cf800d1d6a3a8440b878700f231fc177806880f3002c7658bdd00f200f463e80bd83de001c063823480f3003c63b8c87033e3b2c5ee8061000e037c0068e9480e73b2c5ee803f00f100360058c87001e31dc00380c7011e) (ReplayFast.packedGroup 6 0x166606280c90b3128be33a913c945b0ccc19f89f88ebb1b2c24886c4892b1b2c24a89aa8bfb17f43ae47af88ee0372142c2830f5e0a124fac46f01b917f6196833514590d3e30285fd069e051418390731d15139636789f488331afc27284188987118c2614a2d95a218bc56c4a25836e0372234ce5908d2224a1e8c56907a11eee37a853c893315343dd4311865e2cd2172c2e506210e9624c83a4849f1b3c127834110623b6a38dc5170e3527d62b38b6693db1074324485188ce159c2b58b46872b075c888839506f1093e42888568317157c0c5403d807a093a344c68922ca117c81f46138c2640fa0fec6770ca607f409d45cd8c4a2d5a0fec1fd0b991a4e2c3869293d70cbc51749e7915e261a4ecc5830e55275e1918eb08f7f068408187be9387073c06e80f3206d07562b881d4936f26dc19e833f14e126de4e1833b136d1eb68c087ac8db7460436d449da30212723ded1810f79118e8c08462865746041954353a3020d4a1f6d18107d90e568c08394868f46041a34147a302051a068d18101a10e968c083a4939b46047224137a30204da0ead18103a927268c08ea4937746045ed49b5a3024632015d181005526c68c08dfc801f4604007499ba302266a4d6d18118a525be8c0896e935746045164999a302346a4cbd18121c526468c0911e930f46048664983a3023a8a4bfd181165d25f68c0907e92f746047754979a3023eda4bad18117b125a68c08a2492cf460489f4965a3023cd24b1d1812181251e8c08b849287460479940efa30203ba0e7d181039d25068c0904c921746047e348fba3023f2a47cd1811e9d23de8c08e4281bb460406e4035a30200d224ad1810929235e8c08de891ab15e483d48c18b0e2302309ce230c25232e8c085532226232c38886a108ee11bc8668eda8d2f19dc7b087270d761ae43768545163a166a349c6eb0d261a5a468d06d10f9232e8c091130af21ad435881651ded231e33b857910fa19047b086bb0dda166c58e91b09187105c2a348c19932154c8c3863d1f3922e64a3832f1251228631488a08d4f1aac09446a5875a0fa435286a719fa175230dccef182514ce104861b1b0d08368c088bd041a352489686b30d6219dc09d85f704c23b24393418b81523eac0c584090a6522c62e38dda873b157c8cd4287850e0cc41978a70850f2a2c19d8ad083ff1994054828683fb0aac0ff839d03f917367f285cd0b352296452886c915b18c430b8a4691534604329867710da32947b586491f961ae409d48a5a3021bb48ae8fcb0e4d228e86f9144914333bc627430b9dba175c27b830a873b1aec1ce853b1fdd19462e386870ca122762a8841723b2151a320c54d0af21afc35c85430c8221f244dc6e10a9e14743dd487fa3023dba3ddd1810af2444c3dd887d8af21c9a438c5511efd17362e6919e90db194c60a47b58a461bac84e88cf0f6921ae2bc85b890c71a1c8a243b387660bea42fc2331eb1216662e863517fd2156084814890a70e241d748518ac60de2424c5a30d3221062b18da69067196432541cb85722dda0e3c1cb0166071a418c2b516ed20b62a690989057153c8444315976605cc18a48298a520562407c6632015041e05481069017198c4524805816601da3ffc4b916451ff62de8db08fc3056c35f907a8c2b16f430a85d48fbf26ec4e68a788fbb1f743ef8b730c662d7a3efc6270c362d6a3eeca4b14ba186453145c58d821af4361860f1bda3f8a0f7c5c503de178a0eac1d5219a40b23ecca770fa7142c53a47cf92c625d236dc095183118b68fd8a968a7b14f46c186db16b218ec52d453d8a7a2d848f58a668a7b14f436d862d14951f3622f8c491c450f1e1e383c30cc246723e0c72706d914ee29d84610739096631b82588f7f133471047bd9baa432a1d8c4a9008e0ec224ec6c5093e127401a47bb8e560d4c2dc4445888a41523d7c0530431173e32c85cf04c6192a3d6c09711391eae26484108e7f06bc61143438e7e0d0c4f447a98ace15945a547a597960c623d0c7a11362185c4d647a18c3618c44fa479f867a0cec4da479b840e082454043c9809e0f22279c49709e51e6647c811f12711e5e0c2818d0aa6416a3cac4ff1c6e1f6420147938c3216f466d47858dda15e43954783882e000a3bcc35f21cd1dde49489330a1224b23b5c62b18991d9e8388c468ecb1a1c81f4531881214c23b0c031004204c23aec75d0c6218ec59c475d9a2628ea39bc7370f1513d627b839d09e91cfe1a18f0e8e770234295844d1cf91cde750841086870d0c4f6834d13ad1cc6070910c8e3f25f408f89308e37123c8504715930e23ec08f893a8d1f145c347911686870d141a189d88e0719a434c46ada20e093234bc4970b0e217c375903109e50a5e14d82971ac51a4e3da84db20624272347d0870aea31b2341c677148519ce607832f067a279a336cad706662722335c6cb22e911060c884408617171c185435381fa0d4a323c4ff195105a630f81688c8706447e841fb807e07ea305c6d91989181e04791f88bff06ac7fb45f78ca6464227cc6bf09f113b62768e3a8be7091487445f1889645ca0aac55702a903c613a80f082371bbc08d45ef84ce25922f6c0ff1fc1175e2e38d4c8b9703848e745c9859a46d22d7c6ef23491676263917e8b37194c8a545898cbe40ca2bdc54f20dd)) (q (ReplayFast.packedGroup 6 0x3fc80e497d8cc24042435c0db1d7921060ba84288f2b0eac6fd8c1c89871dac42087f687030e141c090ad054a130a355c61f074e1e5224cc6ed09311a9e376887c8bab153443544b1903a1fbc2ea86ab09610ba635382e892e71a642d485a30d3a46e414981971d0d25c6280861a831704740c54969810630ba4a1c663147d221e4438943241203721fac3f50d8923be477850111e1247e6d089328fbb0cd44d242a3866e0a8a3ccccfb2046081c53746bd8f322612352c0e1123d1a3e28586a486fb0df43ee45ff8a9a1a3a203c0e1080d0fd635e83f48b8703f42ff41ed8b8607b24a0c0611d29035637280d4923f01147f9456d833a15b229ac03b0a690cae24b832a84ab0ad412a491b81d63002487c4511e6d237632a900c865b0cb449248bb9296140460343f58d860fd48d848ad8d8a3c4425990d691570cc419d8ada914b27ec6c9458fa05a163c4c3418b8742062a42fc10b025d0b7613c82dc8f7f15843df89b2900f286c2858a168fb31f6419f89c70a16272a3dfc331137d1ef619e89b8823f047c25643bf8c620efa3ddc94107051e9622d845d0f811ade585850b15fd171635b85c48f4315c40ea80c503a625a23a1c6d515951cfe19d833115b11cbe1998a928e3b2dac2858b6e8d0b0cf419d89a28d0332c4580467f945a268c19d89a48c473b4454a45ef8bde0cc41978a6a8bdf2a0c19d8ac48bcf06dc0d984f0837f06fc56c833114f1169e06380c50192074c1b689cc8b0f29542f790a914dd158619f833314d90fd62bc83f488770c8c83e43f58e7e1caa1c9c5bf07710d7e1fa8c5686a703cc64b434f8f3a2c22181c62f117106fe197833b15210076503833b1439005e1c980170dda0c0c00e86550c0a06fc1a9423382122f2a0dfc5bf116a40a42f08d25046606fa143ce6f1ffa1c9a0f6c3b51f35007600b801d06b2161a00ec35f06a60a1c1af8303002e1bb41c986c9116a16fc21d825f0ef21824395857901ba00740f6834f12ea15821a7c9911bc507b68288e65094226aa00ec0170dda10ec39585790c120e4c2df828706be0074108805b0bc237bc38781ed069d10ee1c9828706be0c0c00b85a70876179c2c3c35f0b0d179e2df88b50bce178437681470d92402417a83b68bcf1bb4331872b20a23994109897904661e9221dc5bf0dda1b247cd83b70466084c21d8e168b4f0e4c2df805b1f3611e22c3c5870b4e0cb4507863715b5169e508863715c5161e19a88ba8ac3276c33991350c6e2842270c05300ae0632143c35f050e0d4a1dbc5bf20ee0e3c6924287872616fc725828686c30d840404303876e0c0c00b8393116a265c6bf430386060ede1a9835f8c0a005a183c35f0d0a4572181c0170dda0e4c36488b50b7e3e2c181848f09c20c1c0dfc3b7037d0c1e2df8da30bc2480418343b987723e6a181c3030c6a18dc4f543038bce22d400b8393132e0cd4311830308d20d6472c859121ce161c07d85a715ca25bc2b04303860618ec51e462387261b242df8f8b116a0ef41da8035073e0a1a2f3c3930b7e178433182868b5f0cec55945a78676247a00bc0170b4e18ec31b89728b4f005c6bf828f0c6a27aa282c0d70987031416b428f851e288220cc0ff05ad0efe19e89ae86a70d4c37a871d149218945ae43538c7618d43118a60869f27e431b8672860f1b2445a85e10e1e130a181ca350c6e2cea0dfc5bf077e12520a2d0f51c9211fa00bc393002e051432d900e828b005c2388145072633ac2df81bf071e19d439742ed88ee11bc7fc428793f218ec14342378cf245820efcac306762c6a0e0c2371fbe23720dfc65b213e3efc2f14017802e05120dcc34106ee345c6ef4145828a189431d8970828b2424311890e8237196c36485a70ae504667e488b5227a0d4c03e408188ea11b406e40178726196c45a86f119d634ac2df805b002e0c0c00b86f50726196c0138ceb1a5604646aa8525028a016c2df86f105da3f341e190831c6602041c7812b20ee1cbc5b2866705ea0c1c0df8db51b7231446728d0b0e860fe43df4119802e1bd41c9814519d634ac02d85bf0de2009c36488b507720ed428f8b3f1a4a25e4119849d006a164c0518b650232077c4c58d4719ea349c0e0816d0c7623b200bc6f5072633ac695805b0b7e196c36488b5023605146758d2b00b622d41da89790b7e1bc436488b516ca3e2c00b84191ef105166758d2b00b616fc378865b116a05140dc8303a05234941198494837306e46758d2b00b61bc432d83c321060e3c83b8b6506060bd403e85e6837333ac21d8d36828b33ac695805b0b7e196c36488b5028a046e08d9029091e26aa08dc6f10d920f0c84185270b5e046c1f0834f09dd051667583b90a4e22d46758d2b00b60ed44bc86c90b7e25f437881b91f161ef400b885f0a0a1a040a2847501b91826376836113b1181645a8677114917f62a687108b9b17343ef44f3803a02ba24dc49b09e50e4e1c9837c8b9b1bd430b86310f420cf450f44f394be18945ba44d58c6218946798b128937185c3188a64861b125c18643e38066099207ac0f50c4a185c486437d89aa22b426a85cd148906e633f83e30c1105160a283570cba1bc448d84f3100e13c424d8dff01720c640b3860503720df435143938bfa1eec3788c9b0cea0e4c89e88aa93f328c4197833b13f128c6507833113ed) (ReplayFast.packedGroup 6 0xd4600e81df147e0f6c0df8edf109a205442587db108a1fa440e89330d1e08f4574425386460e120dfc5c9059a06fc76d82ab06ae11bc391421f961e1a3c58141cb8d96072a103c9c506662b4a0efc8891269072e32c90a2837f075c37a8d90803b188c0df801d03960cec4c48017067623fc19d8edf108a207419782090bb60ea454541cb83be1b2c00e80170d9e06fc48a879f0aba081c50a909903962be2103c9f90f3e157436580171dbe211440e86cf040e22447898df90b76426400b8aed15de1bc415c8b53043e094a11ec7930805077e00e80171dbe21140df888903be0cec2e6801706763b7c422881d065e08242ed8a8f075a2a320efc0171dbe211440e86cf122a077c11e8a1507d2285a11ec0171dbe2114198881d22522b541d68a4683bf245400b8edf108a08f41b541bf911206fa00ec88903be0d4400e44d596f218dc52f43518dea171c4f54229954e281c31b8abe803b0d440ef85eb111206fc00e8a0d1dbe2114425884d0fd21f6c40a82290676285450d8403142508a676f884d102a212c3ed88450fd217ac50289ff080627f200ec889037e00743cd822906760cc456f4229950e2ab436a86f9108a43bc1d48aa8803b22241a8801d0d9608a419d84d5067e27142ae8a2d1ba6426457c44d5837e3b7c422881d10961cf43658f1309aa26dc2ae9099115508a6114898914e508a644481df06a206fc76f8845109a205442587db0fd217ac11488b90807143c2d183a90ace15a421290f9080508a676f8845103a1f3c2ed83a9154900761a888890452283476f801d108a173419d8a1514361a3c50b422986a222241148ac10cfe2c1457d868f162119fe55d8aad0d1e2ad211ec2070479135615c869c87d30fa41d687cf0bb50d4626a88890d021bd419183510cfd1a06506836b9dbe21143f7867f0ab200742e6833b142e28546778069075a13ec258824f094a0daa2e6c81d13fe27dc50082e9875a0ba226ac88909aa1a0211ec81d067608f42ed44d589aa08a2286cc2707e6356a26ac6f50f3e0c8c1a8ceb120161a844c2422991123b7c422881d04521cfc19d9129047b08f454c8af0847b3c4c11e42299dbe211472a881d06a208a4550850d0bb10d4653a8aa3041226cc2ed4229875a0d442ed820914e1077e44486f50452077c3108653201617320efc1df13f10dae84c8a2083bf22240ef82291dbe212c41286cb11121bd419184d50dee1c741b582071abd1c761048d5e86d729ec535836b0cd2426453e46f78aba1e7a26ac9350676135455e41df95821e6c66081de8d031bd419189a10f36357a328c23b048513565428741152108a6444822909aa007430b8a6284531cbc5908889045237dc32886810f9e1bdc285880706762802340c5db214e1a0438e8edf108a0cec0a084a915611bde3e7820704121f4a114c22913f10dfe191837e84532224114888f14ba1bd419188e48453222439786f504521a16191896c8453222439782290dea1a141c188af0b4e1ade435847a8d0b074c7a483230a4e1efa114c5cd0452194435b8685100d1ade3ec87bd132627ca114cb210dee211440e86b70fbe1ef41d68a1d0452429c4f7472f94ba222437a83230e5e3ac4447837d1d622224472cdb3046a3d2c121472f8dea222452e83230e5d09065d78bb504822e22397c12d06fa357c6738db311ea239410382348d6f173437b88450e5e1f7a328c6b70676194455c472f903a40d42ed8229067e1cba531ca090676287a52ec8890781296e286918e94b31a642128a558cce450a11bc5c10caa193c11b91508e3f1c7c47949f38a160cf44f94a518cce0d9a279c4f318d1293e19d8916913f075c2ac913881df06ac077430f913e2f2c187441b86b21bb40a3432ba39a0582186c30d1852154c20d832b132209841414a4b95661e7455b4a498caa2faa1a7c34f1605291e539833115a529164c289d687030c8c1c04a3f924a28f619988e693ab0cf419789d4947726f41998ac4941f26941998a0e934f0cbc4d34a358a1e2b22518c5b71a791efe6ae8c51049636620ecc1d9026d1ef63de8cc68f3f1e7c3df4a2d95ee143c5734a1d867e0cf453949fb8812199c45f49ed8a1a1e724f5c06b0a79276e318862914d119462858aae85b7171c3438f7c819b030406682db19ad00a6014802d094114ee431853b0ca1221e22e845b0e59184e2e386128c3b175c30e48858d1a1a2c06e42dd80a60b72391c65f110d03c62c086b90e463b6c0788b17004222123b2c6e90cb21a1c3b288630e5211841ae85948b370d740b041fd915207f44ed86b90b3509f6788827c934704dc32540979346025c43f89ed0069276e4368de100662caa0fec67703fa1c9a4ecc57911aa227466149cd8cae37ca4e5c16501b9165e84b85970c91271e2af8f7e937f156c7bf42d9854e0b624dcc0d7018a0b62184c6d7061116165a485448837106c2c2496d8a7a25b24d9c3a907562aaa4b6c527131a36f242cc6d510b10f861f085c492d725ac4bb856712d923f625c911a8f2f2f841fb8c9e862b0c545fa43a5986e0e9401a456f8f2e0e0a035c6750ade01ac64d48f18bea31bc47888f30ad623f2002c0050c95268e325864d013221fa428cee121760e0a136cd4b195e09b46b147a99b2e36541f98c3e88cf214423387a916a9000601d80390001072607381c8930b))) (q (q (ReplayFast.packedGroup 6 0x3bc00a42c5a16a2954897428f802a195c808828f11710ad64f081bf13bd0a3e76f8845051a0cbc5fc89810bb10a36474833d147d0a264ea8a3a85071acc0ec424d961206fc5814207892207660ad907b0cce216a00ac5d1002906fe1d589ec806707440ec4015806600541b54033840e005600a833517de0056019833d002a18c450880150c62185c0fe86f5144606fc10a401580660cf401981fd04020ccc12688b907520054410884b0df21bf436a8a34849b07f410082830df2211440e85db075a0932141c6d5158909361268bf880670c0c0fe82010066275436a828280670a244e089d3051a18a401989ce851b26f436a81fd04020a0e14186f8851307f41008cc1051218a431889a5065e26bc5f489e50cea44f410a428983fa080476f8283908a20742ed83a9117109360e58214848319dc785423f8da625c211dc6cb092219041fa421f847e0dea0fec00517d1035e32980d70556268a0efc24f147d03be36589be81db124c1d940bd812a1eba052c19d0e75009636c83dc8037123c44a4005800a029423480ef111202f401280ed03be0b2c44982a71cb2006c23f8469222218244ba401b8aa6163400d89b083bf224c078c2a7083103be0028889017a009405283591a6611a40768edb08fd029600280ef014a07f41ae88b5005502964448005017a00940788cd701de07f4392872103be029422e899883bf0d6c0ef41fd800a03c407781fd06b60d7445a89910cb223e422b8f6a83fb222400280bd004a03c40fe80ee814b074c61480a50e1e443c0c6810b20b507f637a8cd70cb230a41448987043e118432486b303f9087e32c86f50e4e1ac40fecf1d04a5077e2a9865918521c4488486b1068d03be07886f5000a222405e802506fe0b2c07680ef116a22140e68c1081df19641bf82cb01de1ca439686b90c92118423f40f19112001405e802501e203b437a86870d1a07f437a868d06fe0b5c0e98c10828b0dfc39485051a861ac44af8dd681e305140768889000a02f401286f501e20d6c191830b03bd07f619181df93f208ec3288e611aa503c61bf8729205a1cb42828d430d62165463480f112bd05160028889017a009407686f5148a0c8c0ef858b0289077e0ef8005148646b437a8323111202f4012855310c61c9c11d86bb1aee37046868dbf0a8646fc6db9183099a263a0efc6f5000a222405e8a4306fe1ca439686e9111e0c8c8e5920d0bdd04660e9825281eb1fe439340ed8066001205ec6f5002e00cc310861d0dd21a1c2e391c10e5214ec325870b22b100ce454886d0cee0b3416482d113920d743948f610d6216340fe4025817a0014012889301ea28fc104832f19820cf434389e4804b02f407689d5000a1e7c019811901ea03b410486d50df233046fc8845109616ec3d983d121de1cf419782df07420cf4339811d13ca20ac3438025133a1d92076c0050f3e00cc0ef80ed0b9e42ec10f8ac705b61d0a10fc6590df2211442587e9040e1cf4339869d056a0a0c144809b03ca109c90386ac83bf19640ef86cd19da1d0a0efc6f910961cf433986990d3a199c15a872905060a2437481e50d59046608c80bc837315f443141198f3e03d408c81b90df221140e583d083731b544ea4119800a03d40dc879f039603b47fa8118837300143cf80f51e16072c08ccac70df221143f78bf90cda01a410340ef916a03ba076c35d0cb21a1c34588b5235e261c4c8824d01da0a2207ac889043e2fca077c72d0b02160c4c8837e80671e7c002858900660d6472c8469060e03bc8344033806602f600e8a0e806700cc3cf401d867a269a002c889003a02f400281df080618a4318830d051e196400b86f502320b3489e900b06fe19d407a81b880670b342e48589238207941264005817a005c002801d11121bd4019828d048218a41df40338cb225841ab8c2913ae1ad435886b30c420b141a8868907d2193c27b841f0c1e00cc770428da27a19d41be40bd817a0c44002828d003a10ec0118d8b065e2ccc3478b30851b0c4405e8005003a1bd40e5843b12c20d5c146832f165a28cc59882091142140425286a886af258435981d7059a172483489d70bee09841ab8722887702f400283db867a0cbc4f44311817a00144448310817b00741868023000a100c1ed80bc88070014444832f12a50fa688885590aee272a1edcedf108a0ba438643d186d62fec174c81d05d10dae197833d13b90c36002824f867a3012120c0051112087e197833d13c5077e24d8a2f13b61352002c93d03be007444486f5000a185c3188a23037f44f433a8a1e800b001400e8a3f037e008c57b88b70cb23b7c422880115e22b4c1e88af3061a2bd429785670652215a0dfc01d0cb200140df81df147e402c76f884b0e7a087c71e8edf108a212c39e821f1a5219643f787e905060a2404d84270812437c120903f220d0906120868f084e481c580424195fa2c3403485c71efa2c1a002c1bf003a077c51f80050396093a002c01d147e06fc3678a1515f219644b082410009093e367865912c2001449c824f09f6186c50b824190623ac476d828905f2020c120400592c21acc32c8edf10961cf437a89d7058a0d4432580050cce00941b38acd069a2b6a1a8c55903ae09d40c48ed7087506fe00e8a3f037e446432f83db06a22bc457b83d10a162bcc18684e515e9) (ReplayFast.packedGroup 6 0x37c5d883611ade114c14a8d7307ee1d643a287470e9a246c40b87530f6235ac0cb8191032635d46918d0105be352c7af826f037a35f415f42df822203047f890490de60c1416f89ba852b0d846b7845301fe359414980f9185e03cc65780390116037c14a85f312810dae0458c2f007235f44a0429581fa34b40cb8191032635d469182951a010da626d8d0086c303241c78e2b1c12199c8cc435183de369205fc0a9172e057c20b866502b6173c32686bf0d821acc35c826123660d444dd80be82bf057c24f91b28417198437386c719d216fc1de820b0d8a12740f784f886af00c48e4882b083d0d462af83bb0a850d3e2af8ae4831712245fe88450fde2004256818b1c690d0e2b4885d0c150cd629f919e83ef0e2c21181f71dca027a18fc45b14490c5627e8932831b425442f818c86271b443fe8c74811f023c7ed402d805a0f841d243118d92347a187c55d01a90ac62df86e31a4a225c06d82b107ca310a178c34d05e10c3637885bf03da0e4c7cd83bd1a4a46a41e342c78cb2484c8e0861284232bac1978b28841f084410780348003000403b41f3920a0cbc480411383e6044a123d0db0d45067e7aa8383048e067c64e87dd1351091e163824684a3196c22b857322c217047e6854f1a6d091612882451b09092636281f5022e26d2123cd7b048e09441248d66848f31041238c3086170ac48f0860305ea171203ec07d20462b841028a9a836706cc42a42f3965622a2132c1f104ca436c33d86530d450b9631583a90d32207c2ed42df89c613ac0fa427f9b1e09fc70542c5908a210c4008deb05890b6e3b887cb099a11441b483ce85af10b4217428787360a1a0cfca27145105a60cf863902d218cc5b8419f82d2067c53042c992120c5447642c7862a0d0a15dc6e70e090abe65e8be707e632ea14ec50d1ab10a6e3768359061e3962147c5530b09051e35d814684f735bc2288d7484f3005c1b342318d7a219c334823084b31b4c638425387aa1aaa126c61f0e05092e2e0815a8453168c8528c4a841b19a43b1420b876a0ef44bc41ff851e02fa06bc0d711fe082448a41d3a36641ec81881b118460c4a0e6c4170aa241ec2a386bb0d86412444e831282ab147472b41478d7e1b0c17241198232185209dc3a907ce1e4a08cc8230fea12ba083ce2305a6111a06bc20b1ca103361ac878480fb17443cc403d8dda0c1c1b0813a802b005408c80a904ce00f434a855f003a05ac37a85d1041a0d9423a88b90c5e1ce47ee8107225a3aac8e0831f00fa033c65f8daf1aee366c01b829b055d01f6054829d020d01ae2e3806a807b007432b80150abe17440e6803d015203340a38d830e72383458a818909c2042c43f876702a900f603e80d700790516511833b0451035e48c833b130100f600e8015007a035c16388bc81af005400e803d028e073432b85b70152157c17986cb203100f60e6801d002a1bd42e88325028a035c0e986f5042a0c9416a859f02d6145c6af8d9b1d96315412590231462092c01e83711a1a46b46d741458dea0074192814503a7360c6de41458dea007419281cd1172360c291908f0dfa21143f782d51b36174410a81d31abe05140df82bb0c59074e31786fd108a1fbc0e9824d075616ba0e9c6fd108a1fbc525833b069d073600e8657002a1bd42e88321201625b20a3c1ff020e0984623414585aa280c51c8a1904b22c2208cc01d0b0d03be24b81d8803b0c0c00e40d78c6218a437a85d11e5a288a053c6bb0aed01f636589c70029007600e80ef014d007600a80a70dea174408c80d7028a1994720855f2212051c0e681d300fa00744c341478abe19948848e411c0202a458a81890216051c13c8382828f416c0ad872520f5051606b8119002a029c2af86f50ba205140e681d3223a0c8c1298019028e0d6c4cd82c884a7174405381190cba0b220a2c6f504a6035c0a28015014e09ec07f855f00320d741ad87a513cd09ee0a283770232029c37a85d10cba25b213cc0190e561ca40d882a711f101f6191807d12d90556896810703e2414a06bc6f502320b5c00a80a70cae390466885a704f2055406b836d039a3bc41c286570d3e10c43244279802a029c32b8e4119a2169c2af815501ae30cc1b64155814e005432b8e4119a2169c37a837f028a073409b841511ed051637a8c1082330054053811904f205140aa82db04f5051600a86f52222157c32b8f7f1bfe1ac446a827b0b02160c23989e7110a051213dd11108e611ac4cc4279802a029c37a827b04f10b6e0eb855f015206240d89111135a44b476d82ab12f509ee45e8323178509e608c80150dea075c1c0411988e2029e00a85d1014e008c08c85d1014e001400a86f504f2402c13d89d685af1744342411982321744164c6f50d0909e637a8015000a174405381d70ab20c8c17982791d610ad6426881510961cf442287e920ce25ca147cf8d05e50a2644f84f31bdd04662e88119014e0b344364119802a1bd42e880a7059a0dfc08c89d70d6d029e10a8004803b195c4428414802b2fa418182c90f3e28fc00a86d50511005614780150df221143f7801d067a0cbc15a88b8803b211440e80a70742176c104801c851f0a3c1ed40818aa2105c43886b50d66150c82c815b036219ec04040a78cca154420b8871172e442435886b3014e193c13083468593)) (q (ReplayFast.packedGroup 6 0x348c0528d2d01ee30bc0608d6d00b2006c5d8809f1ae612e480c843d0caa0f0204fc09501c205ac2cf8043013e0bac6b783f70b961d1c3a587530f1a07145ce81951aea35ac22d83ed11f60db66b184071ac90bae2ac8459039f3d4c69b847c813f00e40708bb1084210f404f8e0b0eae35d43c68b9c82f3029404d801b0ab20baa052c0f7185e03046b6816b003605e4691836d1a0244cc262908701c201842cf85b10b6e38146ba8d731ae20e4c052852b1ade0a2c4458459039d0db60cc85b10b6e35d46b987ab0ee61dfc8ed85290a5608ce7028d7081ef03046b680430465030606080e101c60db461740c18036010c0608d7301ee3404784816b0b3e30bc2db8d2d0502055e1d2878a81ef03046b9801b02d6167c02181091df635d44138c2f0b6e34b40cb81c50f161d2407b85ca818305ac02180c11a02055c1ca80459a4613ec022801b0b3e0ff41da86a50b9610846b8874b08ae1e342208d2d0b623a1489986f31892421c27b84ee82af0304680810902d6010c0d681791a5a055c6b783ef0776108c6b88827185e07ec8cb8d748777011402183b5072b209c617415782f234b40608d01008a05ac00d859f02ae108404f87570f1a07140cb81951aea35ac27481b282af05e4696804502d6006c2cf83bf013e1d443ab87c50f1a071405d81971aea454c2078d70818313ec022816b0036167c1dd84c5099613246b78d75018205e469682810f121d4c04f84210846454c6b840c19a46006c1ca804502d6030404f87510efa213c0ab40c1884603021ddc01b09f60e54022816b077a1f443ab83bb013e35bc21083bf884635c427b84590036010c5d8882d08f90ef60b5801b0b3e389c3c684110502348c0bc8d2c87770e241f780450b3e16741eb916b1aea02ec2298d710b6235e46968bd504ce17b46b2826b0c8a358a1dac5cb01c23bb2044c4c501110ece084866e85ff1f2c3b883d7002604e200dc01b0e120bfa1d2c74907373c046bb42ff85fe006c29343858a7a35da17fcd73003626346678d7300360bfa1bbc4c509920f942328d74846701647084089898e132c6ba82331a0101b67848c2e8037010c044806d1ada0ddc6b8838b1f4211e423d8d9d08ba35d42bd801b010a39fc1c28467193214921c2c57112d5006e6ba8d6f094635cc1f784c70456084400d8d2c86ff164c4c58d7486ef022402185e885f72f2c6ba40ed9242144a036c089008601646ec8fd908f211ec4e4845d00d902261bb80891ade0e145d882fb0d761b0c2478be281130ddc0768d73011235b417d909b091e0dfa1c9c3f706f502261bb8d73008622e41fb8089185d0e1621e901087030fdc265837b9e82172a1bbc4210946021425c8c2f1ada00fc1bd83771ade39fc42987c90e9e172c03b8caf01d2396c6b2437788b20dda1bdcd6d010a30bc69681f506f50dfe7018d6f07de084426584c71a0235d40da8eb886f7039c01f80770e8a1d1c3b8878f10a60ebc6b78387002611641f284c509be20bc68043778cd6316a1b6cebb1a590dae1828c2e86c3020c657430580863d2207bc1090ffe35b401c80711cfe137c7118e03209235c407b8d2302d607da0c0c17303010b7e7318c2e857f40c4680427197621c420c0c18119bd050e0b7852902c6348a03fcd230a5201fc68040c19c4635c2051c1731d12448a02bce631ad9010e07f80f301f235946578c2f008617cc3984043808635e407c8c2f01fa34b40798caf01fe35940608bb1028606f46b9805719be0adc13884b91c120e3c16980590c0217ec1e384d701450ade61782959ade0a4e1fc8d7684e335b40fac3ff1aed06f62008d76830305ac0b78d23021621920a1c0ff01f2033c48440c791be348a02bc7470ea609c45be404381f230bc0798caf0072037c14a80431cfe01dc0218d6f08a6015c6ba80ff1aca0a4c07c8c2f00c203cc657808b01fa34b406f87450302205c0c88d228087010c6b980571aea16b414a8d6d01fe359414980f9185e01840798caf007203f469680c9018a136485783e50286388c1e285eb070e14a46b88713089e108c3c8840d1a461f943f3818110121d6c3988671057240ea02bc0ff1aca0a4c07c8c2f00c203cc6578039011603f469680df08aa065c3af88170ea61e1c4a0805719be05cc5be82b70385015e07e8d2d032e03cc657808b01f230bc22a80df01fe359414980431ae60a546b68061175a1d240638e7f06d603045d88057037a340416f84c509ae137441d81f5020200d41cb82be85bf380c71182bf9ae240e41338e64837b03240629014818f172c6174043852a35b407f8d65052603e4617806101e632bc01c808b01fa34b406f83fd0eb21d140218d7508aa065c40b404381be03fc07c80f3195e03f469682951ada30bc01c83fd0eb2010c3a387531aca031c0c08d2302de101c04e8d6304ce43620c0c7470ea61d1414a8d6d01fe359414980f9185e01840798caf0072022c07e8d2d01be060448d88171ad6064c6808111037a108c6b8826f8a7e01fa0dec09f02d643920c0c0c5018e0304229844f1ade35c48a9853f12f616642eb90968147028c23140438e9a1ec43a387530e9235941498c2f00c235f46a5818100863d7c1378cdf084605ac0b782bf1ae2348c0de810b175a237c22a8d74852b03fc6b2829301f230bc03080f3195e00e404580fd1a5a) (q (ReplayFast.packedGroup 6 0x10c27b90871f4101c600d8cdf02e204143a287470efa1d4c03881588197006c66f8d2302e230bc0708d6d03f235cc22b82ee80e3006c66f8171008606740cd8d751ad611844b3894706d901460218fa11b3a4502007cd6f08ae010c5d8805100e230bc8ad847d08f635d40078caf009202bc11181e480e301446b7801b19be01c407380cb0e8a1d2c3c680eb02d605cc65791570a9614fc73f8d7505b60afa075c457008611ec2cf85ad038a065c6ba40cb81ce006c66f803b1ade0a4c03b40519ade06ec00d8cdf1a4604140b6819100a230bc01d80e701961e2c3c487490efe01dc0ac809f1cfd032e0dd8d6f00a230bc073801b19be348c0c8816d08ae010c78b81c480a3348c22b801b0086456c23d8d750b6601446578049030e02b2052c01b19be05b40828d73014a3e5461780c7809e35b2060c01b19be10842188839195d003602189c908ae006c66f87811ee200346b28965054a0aa2006c01b19be04140c8878102b214a402189c9015635e402c8d6b055600346b78397217e171c803400d832202340338453001902ae15382b31aca01646b5404f8722013c46640a58036337c04480e7173a07e46ba8d6d204238146b7852907ee190a044c1910036337c0828d01011230bc073853503f21e046b68159013f14a470240898036340466f81051cc635b47ca87690ee2433c208806d9ade1314711405981d63d1a007c4570b3e026400d8cdf0086010402c8d2d0b6e069436d828b00da02cc0d181a11ad63404155800f128e04446b18d6504d60224601809c8113358c6b9801b0eaa1d447598ed30b3a35b41c88e05085642448a890b30dfe352a036cd730116115c04c801b008601b407080e5185e35940158965128e35e46b58717121e35b41c88e05085642448a883c880db131c22880671d6a39f475985290b3a38146b6405981161144033801b19be010c0cb80e302e63e5c0e2828b0f16272475081ad1a02133482f40518036337c020808b08a2019c2cf8105033a05c40258d730b6e34b4071844117aa3e5c3c4826705161dfc0ac8f710a52095c59583e31ac5012e00d8cdf020a1144263856d0a5238146b680458b3a37447ca40398a56457a00dc0451ade116401c805900a2006c0228d6f07ca1c6c0964039808a35bc02c803900a2006c1cc90a10ec100fe01f8758808b01646b680391ae6014400d859f07de01142518555097a043c0258d01099647443fd87cb0ee20b6c8b584111aea031c6b8404b803601142aa8059007212f4087871b094635b41c48d7307de44cc696822b05f501160288045195e012c1d98d00809700e46b980591ada0fbc2658211007204d4025804300a2011465780ab0cca0f3400d8bb11c1613c2022c0391ae601646b683ef079a014400d859f008a3404265821109e215d42bf85b102c634b404f8d22808b012c00d80590136155c0228657088d012e01c8d7300b235b41f780510086078465780891ae2108c0368d01009630bc35285cb07261d1426284c70f8a44cc6ba85f11a5a06d40a1406d811235c4021805103c232bc02c8d6d007235cc1f784cb06f601b2044c04300a2078465783cd007235cc00d859f008a3404265808904f616c4696809f2416348a04fc7370881011601c8d7300b235b41f780510036012c61785cb0e8a1f2c2ce8d750b6206d48b38d2d03020112044c051007235cc02c8d6d07de006c2cf84cb1f8a1f4471387c70822145469181fd0216206202cc01b00b2153404f8d6f011208ca04fc0590976014404f85368113010c0368051008601642228caf007235cc00d8393098e16ac6ba4059807235cc02880a51ade152c65780591ae2398c6178089072501660528d6f007235cc7318c2f07ee00e47318c2f00a2152c65780a51ade01646b985cb0e8a1d2c3b8878d0f8e030425181310212042c6808d2309961042060c0391ae6014400d859f23a2144468084c5098e04248998d7511be348c2208d2c814b027c01c805100360b4c89285370966029423891fd0709029622c80590086073a04fc09f195e01442a5409f871e0424680810b1a46066408080391ae6006c2cf837702723a84713878b0e9611046968ebb185e06f42e5403980a2006c5d8809f014a00e46b6805909720e3c29b8f3121ae04342ab8661020e401c2df8c3680730304021801b1e1230bc0528caf007203842cf85b70b6616b46968d75032e032c6b8844d0716108c07b8d23025607240a483a50fc505261b78d7100a22ec4206852902c606bc6b583711aca3f744dc412b81c2055a07bc16f03ed032e04f801b00a2388c28b812c8183010c00d809f1762116403c9018814b010c00d8051176202ac80d81e0813f027c6b680510a9632bc25c8059003616b46ba85b71a5a16cc47e8c09025610ac69191f51ae205bc29588f2813f006c2db8d2d0b5a35d40cb80431e1230bc073827b1ade019c2cf83f3007e01dc3a2874b0e921f2c16d878d1f8a34040e484c50212052c0a481b3110218246b58eb5069225da028c0511ada027c657817f1a5a05f46918191003605ac2cf8085185e039c0ab81c480a3027c657817f1a5a05f4691819100a205ac00d8043087e0bac16f8d6f0b3e2ec407381c50f161e343a480a51a96479406583f71aca35cc4649018814b3cf421f8bb1159e09dc13f8d651ac609ec303409f82f2) (ReplayFast.packedGroup 6 0x6142738caf10c2108c3c84013800235c46b18d6d0036337c0218bb11aca3b3c6a581eb216618443d38caf0fce08e4210847b00da11f2008c2df001e35cc0de80e70036337c01d8d75036e010c22d89630eb21d1c3a98011195e05cc04e826d002635da008c7471cf61d14769801b19be00ec0db804308b6258c6b180931e7a152c485831f04ce05ac6bc828b074609740088316801f22e46ba800f1ade00846b683f11aed00866ba88b9001e35bc7318293185d003e021801b001b136423285ad08f612041f290af0216154426891270a3d00060068001009e480c6ba4001804232bc0008d2d0036337c0b980451ada011c006800f08423b2c6178e7f0769013e0008d2d032e0084657801b19be115c071800d0086388c26284df021234043b980a30ea6167c060847a80430084027406d83ca088c723404f800234b400680431762021c0074001801a0004657845708620bba000c305009e026c0228d6d001a30bc070800109b235d40848e270e960e6a000cc2f098a01146b6800d0036337c6b78e7f00021d143e587711f8a02ec13d905f06d1013e0228ecb009e388c73f404f8036011466f804f1a4605c47658c2f1ada011c1da84210195013e045800d0036337c0248d01020601bc6ba81a113060a2c7118d6f04f6133474f80e101ca30bc7a58d6480970f3c266877b0faa3f12024c11111b50116083800d8036013c657804b009201140068d6d086a0432006c06d02d601141cb845f00e2348c0068d75033a006c66f8105009e32bc6b98f950ed21df40ac8529234501b60278caf00960124021806c808b013c657804b0092010c022806d886202b2022c00d1aea35cc6b7804b0036337c0388d23020a05ac02280c6809700346ba80711a46013c6578d730812010c5d88c2f00da03a40738d651a5a115c21880a105ba35bc1fb807502d6060c0258fdd1a8901d6263801b19be152c0fe8d6d095203b42ce400d801a013c6578021887210dc138400d88c2006c66f80711a4604140278caf1ae6010c03a8d6d001a02c40578e4702d600846178f9503f2107c3b480b30a523e8a006c01b19be01d46b6804708c201c46918105011a013c6578d730086099c00680210092014c20f8c2f1a9614a403083fd0c8634b4068828b04c2358c0f5825b0f461cd41c480a11add003603a8d6d009e32bc02180ad02d6003469681830131003600d8cdf1ae601c469181051f2a1db400681b5011102665d883ca80eb013c6578043176243fc21983ca80e3013c6578bb1086201d429c807102d60f2c43a407180ea15040278caf00e235d42188d7301322a240d281e50a9634b461781fb1ad9026603a853900364244021804f195e10c46b98cdf1392026443a854b192e35b40fe84a915ba27c204cc075009e32bc0388d75086235cc04c840902f62c946968197013e029461780e700d9029614580491c8e00d4133826103ce173c6b1825b16c602aa04fc5a10036337c1c38391072e35b46b784a907de131c05b4075809e32bc0388d750862115c6b9801b19be455c8b184f7083e05ec6b68d6f070e34b425483ef045501c6218853f03620cd40188dee809f35cc00d8cdf008201c469680e302e6013c6ba845700ea348c29f8e051ada12a41378d01020634ec25b859f08420b0406186eb09e901d60388d2d009e35d400d8cdf02e635cc0828191011206d4006876d1f2a02946b687891c0a1dfc414400d8f160032038cd730132006c66f8305185e038403a8d6f07ee172c0758d2302e207e4038809f1ad903ae1828c2f1ae601d46b783f70b961d2c3e387470f1e1d143e58409020235d400d8cdf0a7e381470e8d6d098a12a41c4916d10f2144c1d884530c2e0c4a03ac409060a04046ba8043185e35cc03a8d23035602642d882c1018622142c785c280eb038400d8cdf02e207e40758d6c809f1024080801b19be01046b980431762038c0cb81730b423ee40e28421009e1e2c6b68eb30b3a01d46b74101985e0384036407588be13dc03a847c8143010c5d88431010f13dc22f8a5300eb20b423d406d9ae2010c22b806d08f62ec416b406d9ae6006c66f8c2f007601b42108431085632bc6b683fd02ee0ed2036c59f1ae6006c66f8c2f0076021c03a87450e961f2c3e380a11ada0ff4254806c8143006c70290910142194c7e685c10781028602180d2810f30bc00d804301423814848808701a502862cf8d730036337c01d8d6d07fa12a403b87450e961f2c3e3806d8b3a01b428840878ca63f341e085dd0485004e16f88b50036337c020804301c20ed42e5883f08421d143a3874b04ce1f2c73d878d021e35940098d230142128c10d808708ba00ac34f82d921ea063c1b781d1038634b2043d0db22a1004e6b2826700b622d400d8cdf020204ac6bc91511ea635bc04383870026134c37f412b8086117434f82a705b243d436d836f0b3e071c69641019aca099c02d801b19be085c0f885df0bba3ffc00d8cdf0202040c4bf8d010c9206b4015410f84ce016c1358ef51ac504361c888b309ed042e857846502a21652084c01b19be131426f899f1a01041e07584570856003c1778d2c81d703ac1c8845f1c56425c711801b00862ec421587cd0b8e0924069847b1a56445c1e040f78116006c66f80430206068474f905f05161dcc36d8753107234b2075c42b1c46))))) (q (q (q (ReplayFast.packedGroup 6 0x337c08188b5060a30bc0048d2d0002010c2e587450ee204e45b481a11ad635d448580030061003e21f8055001d00860098e0908b222d41c7801b19be0c14617803b001234b40008d710122010c0d390211eaa35d4145844d007e35ac0d180210056359406780e9128100fe0098459116a010c7b980218b8e2db2009cecb185e0a5400d8cdf0076004c0b58021000235c46b7838d00ce0024696809117620dec8b5821d195e1f5473d817b0e9e348c03d8a2b020a03a439981211aca080c78e8d4b00a62322009c013001234b401f85b70b6216d46ba8041001234b40d380011ae2006c66f814d119e42048128d230a561c7a020c0091a5a00fc2db8013176201040048d2d007e16c40218013034e076c72c801b0b6e0aec2da8cdf18be42046e686f310d2219c38a834106aa0bb413c860f046100fe0048d2d0026069c02181dc804300246968013034e010c01081dd007e008426280091a5a004c0d38bb1029a01060a3801b0f8635cc0048d2d034e000466f804303b605348248e571a46152438a88ef167a054c45d403f804200246968013034e010c3eb4021898a00246968013034e00fc46d8049022a05342db80091a5a010c01081e2807f35cc26280091a5a004c0d3801b176205340a382bb097e0c02010c29b051e0dfa009cecb1a0235bc0008d710036337c617803b00260adc01f916a8027010461780131a0235bc26284cd1aea0a4c6b780091a5a00046b88e1d004214a421f85f1195e1f8c3a485ca808339fc45c4021801234b402180308027006c66f8d01020600046b88d6f0896002469680430842004c6b68423195e008473f804b006235d201fc7d10faa389c3a7880520bd008600487751a59004e68084211ade00840098cae806316c46ce4013801234b400980011ae200c41c08d72806300046b880091a5a16dc028829306f500866808421000235c46b7844b001234b400d8cdf1762152c79e817b0306348c0cc80211aca398c617803b01d200c46b985b705de11e422e8ed90c1a35dc69b837c80630fdc265807705fe1d12010c54b00aa232478e40139c3230ba007c459001e3e844af80ac801f110c03c909480130dac0048d6d03ea22e2004c0090036337c00780131a02040c01091230ee63a8473d878b006202d45dd82811ae6167c7318c2f0076048c25187090a4d00c600480131a02008400d8cdf020600046b8844d032e024474f883b01ce35948158c2e8043131426680208027004c7318c2f1aee10041fc8d731ff635ba010c2d31add004e00780211a46025400981ad05be00046b88009089a065c00d8cdf0086018401d80e700ee1d143a587cb0f8a01943c6828b038a037422c8d6f071a45ac2b284128027002400d8cdf1a02398c617803b01ce01dc3a2877105b6004a010c009000235c400d8cdf0a56190c16f4013a24635bc008c4c505a5003e00d8cdf02d605cc2a58cae801300046b8801b19be35d40078d730012112c6b78011002630bc01d87590e8a1dc40108d6d20420e3c6808377224500866ba800f000235c4004844f1af200446b9801b19be004c617803b0eb21d2c3c687470f1e1d1476980bb0892010c254838b075e1084211840b195e190c0498d2303621eb406e802b1ac602ac6b2816b2166325c6a540139aea003c0008d710012112c6b780111ae6006c66f8e631ada12a400981b509d23ebc7018707006213046bb8b43002e053a009c01b19be35cc25480011ae234040818044802335cc0de8c2f1cc600446b64009801e35cc00481bd185e015c0078d73001200461fd8d76801300246bc80111ad606540078d731aea00046b880910036337c0218021185e00ec073875900261d1c3a58291052e1d4c3c68d650f5a00fc0d88caf1a4609d40b681f91e7a35b2010c0091af200446b5800f1ae635d40008d710036337c0218021008e010414882971aca1eb402681b11a96348c082816d1cc635dc6b685d307163e541d887c90edd011e0078d7500ce35bc0318d0109d235cc00d8cdf2042380c6b684c109522312020c0091af200446b58195000235c404880430ebe205c3a98787007e3a4c657403f832a006c66f817316fa01640e182671aca0dbc2f64009802235ac0ca80011ae2024400d8cdf053e00246b6803f195e0104071804705be004e0308012808f006c66f803f195e05cc07180091ada00446b5829f032a003c6b98d75000235c40488047185e01841fb8eb51ade14d48108d00808f002402b403f801235b40078d73007e25a402a804307ee35bc2a5843f05d63e8201fc0111ad60a7c0ca80011ae2024400d8cdf010630bc030803b01ce004e7368758801300446b5829f032a003c6b980011ae2024400d8cdf0952004c617803f001201161b08423096d00fe0008d710122003c6b980111ad6065414f8013185e006c66f8083195e038c21192170ebd00860718360802701841fe80e71cda00fa008c00f1ae635d40008d710036337c02181b708b6258c6b180111ada011c254838b002630bc03083fd01ce00fc3a287470e921f143c783af084632bc049890b1af2023c5208191032601fa009c01b19be003c6b980111ada12a46ba80011ae2010c0098d79099e242c6578095084612dc0828d228027006c66f80111ada011c6ba81b70086116c4b18d63037600046b88299002623ec04a80931a46) (ReplayFast.packedGroup 6 0x24bc1dc8f9b125a0e8401489330a4233c46e5893c805316fc0f68661233a0ee449788730562082c0148931127a15ac02fc5bf125224bc49686c710e6017c036892b0cc207b48ce805313560ac2036c4ff0db237141d387ed1a9e37ac1e68d3f0e31017e1108655210500f601c893b007a241a01cc03f120e1964439801d002e00e449c822d127a3b7c422805f126207a4040892d125628fc11f83ad19de338c25284b080bf007400b8039127208b449e8edf108637ac166805f0cce0d9c85a8a3f06823b6c499405f803a005c2e88039127208b449e8edf109a205442287ef00be0d0442b8567125224cc0df81cb1259017e2e782cd0cb221cc83481bb01fa1694142893304c207444fa4039803a005c01c893d23fe224c49b866712021b44660821f062500e6036805f0c5200fc76f8659108a212c426881d0fd21f6c40a8925147e01cc4988039125608f449440739dbe210c6f588451002159c85a8c4b10ae199c49b83290a6240fa01ccedf108637ac43980bf00722942036c01d120d017e499806d1262017c49e80cd120d017e4998907007e196403689310a9a18a402f87111bea0a0a036c62900e601b44228c750df23b7c49b86d3127a06e44974073920e017e49586290ba2017c002893d0402085436790d303960eb4496406d8fde195c492833311ce402c49681bf125100f649485d10d8e00f449b8021120218cc02f892b0ab6385c1ce879e807b174430c806d0ba2186401e86e100e224cc2619211125901c62ab919a807b00f4036c92b00bf01b449a807100be24b2038c03f004628fa02fc4a300be008449b406f86622452036c935084224ec00e800511260804333822d12720b94494405f8b7a0eb4094881b124a21cc036841b0636017c49d406d8b7a248c00086df05c21abc2438489125e24c44608a3e8003248c2f5893b003a24d4444888d00022402021c6c70c3e1b5c381820d061220d441e8563103a1fa440a8793126a198c021892700da17f44ca851b06f228fa036c6631266159c498894317e2239c49687770099019e51f89290063019c425873d0061019e31a82591a6a24bc4c0891f11b23b7c49e4031925618d434e8031124e18d40b5886f06de292448f8933056a34d2032c92909f6141c4c08073125d018e1a7891505723604441402984be1b8466c917b11c21b1c2df889900520c340318da3076e38cc17a827c80c7414473284a107ca0c2c69240299132097c3bc86e119b245ec47086090d8e198c6749057076e0c2c014897b2105018637086eb0a45014e66a85e280671b244e6806105fa014c2e085f707d6295c32d86c9111217848f786a310da11dc09b806512be00cc1a98d370a9a15542d5838322363aac0d785b300ce23c41a0806280cf018432d86a314ae00cc44486c912be0d4c2e091ef0bc20bf42aa911b21f60b22031c4fb00c60c7c0d785b90aaa446c3cb909280cb196c23b85c10bc2014c69b85590a9a15542d985b5088a0194033406380c610041fb8dc680cf446c036806706722572036c5f500cf23ac47340658b82196c2f08e3302cd018e1af8c5880c301842e0865b0bc2403c7e640619112196c2e0864f04e62372029c5c10cb617842e0865b0bc6170403085750bfe125c029406180b219e42e091ef00ae196c2cb824111c2009c52b86c9046e099413190db038209dc80c900f08ee398c7058e332236420c06e84f102ce44c42f3819e80b3194c123915080af413c17e40558d920b3a008c0d70021014e2a685430cb641e484f40518f820a24027c6bb07d100061918000809b0e9c42085a880970e842b9404989120b12023c49102be081c093887e808b15ac2468d2f13f614b201ec939007a0114023893a808b011432e887309da45ec23a846d125224dc49188731202483c18e8ecb044e189c0ea8d69187224bc1f583d5048900061138000808b00f402380451275011e00a89350cee092c4548e050ae5011658c89230cba21cc276893705a20754480920f044e0004191847119e24044290403d90e600f2021c345124901062df85e120ae0f62010c929004224b400d8935008601044974043920224a431986e1098a1e5406b868723fe0b1a00dc9010dc221cc44c85bf132e39e433388e1127224bc00d866103da0d44692401b925218e4496892b0036371433187f3122a1cf434d404191c224a4010c933008224d473c8925147e0cc418880211229010649686e1098624e433e913d007f24541988924807700ec19689268077326c33a913d04c900e61a08925068a0d344938923007600fc49d839d0dce0c6c01c81cd0172127c5e5403f807624bc36c85510cae307c00b84170cae41ec8d981d90ac6412436086b90b8e1c6418c8667220e193201dc873092e1bcc83d80390ac624ec8c586670f0624dc6258081127100e61ce831b03a500c615e89008043198c00dcce9233a0f6402d8f9e8027233c8e58a370a89003e009800f042a0c9c6af4013953a01f400982bd1149004e00782d5064e366a008c91d126a0814486400f828a29fa006c57910fa0acc3954009825e15ba000c8b9000235b418281f5185d00060098011060a30bc00980091a5a00046b8801b19be010c5d88d7708b20b4c70480211a02003c65780e1006210046b9800d090635d4210844d0342042407b87731a461dfc01c40318036)) (q (ReplayFast.packedGroup 6 0x3630491130dda003400c80070a9a270c3494009801246bc0074009803e001c2ea85790a9a002406287b507a615ec41581af1ec2034a004c0090642003c333801f0032175427d91130056009406e847701f2033c48189131212216448840258d1a003e2bc872d0d4e002443e86bb23622c7435c8c990a9a20cc0128697001d00962bc86a7004900662bc854d08ae117446840078af215348fa800700121a5c4ec812d06560f4a003c54d000e1ac43708019001215e42a686970caa0f2c0074007810a15342bc9113001a21f422e80070a8646c40b280bd12f6425c20e863d12be3e7480786c90c42435c45c8b8917ae0fcc5e84007803e21f422e800d0af21cac0b585d5010a15348fa811d09f6002488984850d6a1afc3618491092e0a1c01781af02fa338c05e897b0056037411288ad01be195431f8f63117206348628037000e1ea4157829d04aa02743a88ed3216630ea017c6b510fa15e42a685470c7a257a003c2f902d229340038a07140208d45048119141500a600488c6803f007c2db8498803f0024463801f01fa15e4396872b0d7646c40d291131109007e0d48009003e0acc1b1401f803e002443e86bb0d7246c458e88330af2002464c800e803f00242bc854d003e151c2a181a50d76089200fc579003e0096004872d10fa1aec8d88b1d22a1007e364854d20d50026012800903ae1e7a004c029004a15e42a685d50012007c64c8f0b10fa03d439686bb06ba279c2a18161026611cc0178e3f22a20d5c291401f8af2218c2bc80090a9a007c062834b0c7a175472c900f1f3a1ed200fc01f005200944f38382803f009434f80f0801315e40048edb0e561cb415380ff009d002601480250af239644f380ff1d62002464c8322801300c42bc8e590e42002400f80338c7a402a00fc5d50af2153429181b90f6900262a680250052279c0798189006215042bc864101fe2c9472c86c711360024362801f05cd00c6012802913ce1754889835b0af20d744e1847301fe3ac41618e750c8203e44658b2502d639641b7854d0af640942a1806118ce04bc862887d1a42007c01b885111ae29342f28235117205a46888d4104d23182014c0250af239642a680db0192036422b846b110e1174028834a804b15342bc8029004a00c42a1911307961ac4006887d068e191416580f31ec500962bc911300520574012835b1cb200cc4e189911d62453c0eb83230a9a1b1c44d81fe8067153405387a480631aec24f859b0e5500a62a691b10d6a0f2a012cedb110e2642010ca4f000100460ba82b48003004449a8033000224d4008c03d00210006483802510e600440108939132e24dc01f8001059a0c1c1ac87bb1cb10096008802106ea24e2010c0110d2a019c49d86e10042336423c402180ce24ec34a892b004224dc01284788043019c49d80110042241a012c01119e2147428d892d1252094c497401b92520e9c52d892f0022006c36a892301f6241a00dc0110afa1be4425873d1145004600d8011201628fa00dc9250cb201ba008c029004a24a423c801b126a00e449d8025127224044928011057224548e28a3c802324b4014892b003624d41d68025127218ac01c893b1c9e00448e28a3e803700a40128479007600c4021893711c2006a021c0291256009449c8929127a010c18482a30f3e0d0449389851db500ee0128939125218e44804031927624a40148025127200c451f4029805224b40198935125200ec03889328077009449c893d0ed61fdc33385630ace1f844984033947e0d3c01f4029927600e449a8025127201944808063147d009649e8025005200cc08d8934806700cc035803912761b1c245403388e200ea014c025125a24f4495805b006624d40268937005224bc4948c1d18c61e4a019c6c7006600ec444857300ba1b9409e83c30e1240241c788a705ee044a02dc05b147d009602f80251255017e51f813f00b724ec013803912690096494893d0842009449980330aaa24d40268039126e24ec36b85bd0f26186406a881b125e241c40683d502aa17e44918227120100962108929127a016c49a805f00da009c8d5892f124a00941a2834d00e6249a02fc05f1b3d01b6494842100b624d4036893b235624bc1a1866704a222fa036c6cf1c5e239c2b085a30ace01b2039ce79124501b60f4893080d724cc02f892900d615442ad855f126224b447385670756200c0a9892480d700e47d4893a80bf24a427d805f194224ea02fc0390a1e24d401989328077017c496892f062a1c4c8e1893312521484323884d00d624ec01c8e5d126a24dc01d888880d73dd436e893680bf24b449783150db21c4c8e189331272017c49a89290f7208a449d801b126d017e49c8713238624b449987f71251016e49583a9007224ec2e8804d126e1e4c30c882302761fac40a892f08520c3c06a88e70a9e05d42d28930809b24d401c893b120e39e40354029926a24a449683ad0f26208c3f587f5102a00a44998777174e01342d1879d0812239c2b18fa7126100a649a8039127624a43c9881b0f6e146c480832d124e395c49182f11249006e371802919b2016c49e801b124e0ce419b88e71016245202dc6e319b2017c4ca854d15ca00fa014c5bf0dc600a449c82ad19d6196c7ba805b076e14840f784b515ca084a014c0290d2a11e2014c5bf1252) (ReplayFast.packedGroup 5 0x5e444802712ae0094425873d12921a64333915103e222fc00b89510022253442287ef1b8a252c2aa800712b609344aa86550b821fa443d90471a06125404b80131f0a008c29f90c9024a072c474833f122d008e4a486990cce025c8fa882b0742296200dc02510961cf401389570036253c86f824a80372564008894d004a210c6f588451002001c022895a802f2564008894d0a0e00944268815000e329c4ad401192b2005c4a980110036255c006867512aa18940f9401b92b200a4008c01712a6256401189490d92001c4ad8877004a212c39e88b9004e255c34c824d0cce255432a88bf0dde10240088951003613dc458896103bd006e43b8959000e256c0118949004a22e4013895710961cf400b89530d32199c45f84090022254412689550dde170444486c910f6125c8238055210e092408b871b041e252c527801a8023212c39e869d109a205442287e90a1e109c2d483730021009e00b8953000e009c1464025800e256c76f89588047256401188b90c7607ca011c01712a61704011894b0cc2001c4ad89591dbe00944a8804901de253a012c0170442254a011c01712fa254a00bc1df12b20c0c003895b00020cec48b8edf108a005c4a482e912962564003895b06063b7c426881510961f6c42287e9103a072c4a8823d1171005e48389590606001c4ad80010676245c76f88450d9e21ec2af80170d96011c0e590991172253c4a88ee312ad005e0548001103a252c0f982090282129c08e8c651f0e2542003c959000e005c4a9800110f60cec483824f122e0074449835908d216444b781f30d2208246608954802f25640008017108e1fc419d824f122e203c012894b164e012c11740178002005c188824e802f005c003800112b200ac011802512a100ae36486eb0ae636ec01489570d060bca014c6351171008e2cf8959002e20dc40980070dd6000443d833b120e093c48b880f06462c9c3d0884912ad005e00b860512ad005e4ac8017106e241c86f8892800f000400389530046009619d824f1f02245a011c95912a2001c4a9894d00020a84011894b067a23a442287ef062225246e288b88047001c4a980010676093c4078916800f2564000800700020cec48b802303bd001e4a686d3129622ec24386fb108a1fbc08f806911d2252400a80170676245c054818b18ca253c0038950803f10247d340198c3204ea007c6290d31003602c888880131b8c32a8689008100160028d030431001e003857910c5001e01480090a9a15e400391130032302c006800f21ee3e744e1863d069500360d788c323990026007801f0baa15e400486ed001a148c2bd80330475))) (q (q (ReplayFast.packedGroup 4 0x140c11440138006003c4a8800b12b615a4650894c8023000c38086e7127e1b944a68f7512aa003c4a8800503e6089c00889530cb6483c6c485031171004600181f30e021b9c49f86e5129a3dd44aa80010a66121c246894b129e07a4527400b80162544007c0030002077c19d91c5122d002e0ef800306ea00844ab80030dc200143638659117a338c8058949129e252c45c84891b920e9c284856309560f7c3934007902a36a2002c8b9000a255431381f2800b001c4a9800500ae255a003c1f30c6622e2002c1f30c7222e2001c959004e255c014802712ae001c4ad8959002e003c333866912aa171c00586f111c6000c4a58011129e056c3ae82e300090046008894d000e004c4ad4003804e255c003895b001e19a44aa85c70cce005c4a98025108a20043f78011129a2564034894902b6000c4a784090ad6400a009c56b12b2001c4ad800b004e255c007866912aa171c3338011129a123437888b90a0e3d14202400b92b2005c4a98025108637ac008894d000e256c49f8015003a25244a2800b06ca08fc68a88d3129625442b1856b0aaa253c009857b064a34242668e231b55003e4ac802712ae009400b895310961cf4007401791720094425873d108a2004013895700222534003895b00361a6433388bf0812388c00b89d1129d) (ReplayFast.packedGroup 3 0x3c4a8800b12b6158c2b387e1129d001e4aa801312ae004427d800f12a2005c33388b9001a254c5d3879300321024411894d000e005200bc00f12a2002c4ad89550dae004427d8343129a005c2b18f02802f22e421089550026255c00a8409174e09444a940158022000c28c894b001e2544005895b117231ac4a78fa703bd004e008800f12a2002c4ad80030026158c2b48567129a253c28c88b9129600544a4824d074e20d43f48425003e077a00ac00f12a2002c4ad80130ad225342b3894f092e158c83d40138016256c45c86d70419004600187010022255c0078951000622e4009800b12b61b8c3728955129a)) (q (ReplayFast.packedGroup 2 0x15cc029900b005a38cc01a400b851a0d3c010400783be2554006800b12b61b5c00884fb001e2544003894f0ace3c0a003c0071292255400989570cba4684001400d800e0054408881d0006255400989570cce00344a9800712921b1c0f98891122e22f40ef40159292199c00a801109f6003c2d18950802b) (q (ReplayFast.packedGroup 1 0xc00082090042004427d80050d8e19641ce8ce3201625244a78e1f1295001e003800b000216fc00186c710f6077c19d8907122e39e4331839f0012) (ReplayFast.packedGroup 0 0x1065e077c0f9800712a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29750 : (runProg 6 (evenMask 217) (s29750,get4 s29750 0) p29750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h76 h84 h90 h93 h100 h104 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29750 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R Z5063 u84 84),Z864,Z864⟩,⟨Z1838,(R Z6746 u116 116),Z1838,Z1838⟩,Z2656⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4003 u12 12) u76 76) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1123 u94 94),(R Z5207 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6889,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,Z2858⟩,⟨⟨Z387,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z387,Z387⟩,⟨Z1376,(R Z5377 u90 90),Z1376,Z1376⟩,⟨Z2245,(R Z7217 u28 28),Z2245,Z2245⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨Z691,(R (R Z4862 u12 12) u76 76),Z691,Z691⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5990 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2435,(R Z7610 u116 116),Z2435,Z2435⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z918,(R (R Z5085 u84 84) u90 90),Z918,Z918⟩,⟨Z1924,(R Z6791 u116 116),Z1924,Z1924⟩,Z2673⟩,⟨⟨Z270,(R Z4131 u84 84),Z270,Z270⟩,⟨(R u71 Z1158 71),(R Z5247 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,Z6928,Z2131,Z2131⟩,(R u104 Z2920 104)⟩,⟨⟨(R Z461 u12 12),(R (R Z4782 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5502,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7303,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3255⟩,⟨⟨(R u7 Z723 7),(R (R Z4893 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z6262,Z1712,Z1712⟩,⟨Z2461,Z7708,Z2461,Z2461⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,(R (R Z5127 u84 84) u100 100),Z973,Z973⟩,⟨(R u104 Z1965 104),Z6830,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u117 Z2757 117)⟩,⟨⟨(R u71 Z318 71),Z4366,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1205,Z5302,Z1205,Z1205⟩,⟨Z2186,Z7009,Z2186,Z2186⟩,(R u121 Z2962 121)⟩,⟨⟨Z531,(R (R Z4800 u12 12) u76 76),Z531,Z531⟩,⟨Z1553,(R Z5666 u100 100),Z1553,Z1553⟩,⟨Z2339,(R Z7466 u116 116),Z2339,Z2339⟩,Z3339⟩,⟨⟨Z774,(R Z4939 u90 90),Z774,Z774⟩,⟨(R Z1759 u100 100),(R Z6554 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7768 u28 28) u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3898,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1053 117),(R Z5184 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2018 71),(R Z6861 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z335 7),Z4702,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R Z5346 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,(R Z7105 u116 116),Z2226,Z2226⟩,(R u121 Z3045 121)⟩,⟨⟨(R Z646 u93 93),(R (R Z4829 u12 12) u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1598,(R Z5705 u100 100),Z1598,Z1598⟩,⟨Z2396,(R Z7550 u116 116),Z2396,Z2396⟩,Z3385⟩,⟨⟨Z808,(R Z4971 u93 93),Z808,Z808⟩,⟨Z1805,Z6716,Z1805,Z1805⟩,⟨(R Z2607 u116 116),(R Z7838 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3754,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z879,(R Z5068 u84 84),Z879,Z879⟩,⟨Z1871,Z6757,Z1871,Z1871⟩,(R Z2660 u116 116)⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4014 u12 12) u76 76),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1128 u94 94),(R Z5222 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),Z6893,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,(R Z5394 u90 90),Z1384,Z1384⟩,⟨Z2253,(R Z7248 u28 28),Z2253,Z2253⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R Z702 u94 94),(R (R Z4867 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1663 1),(R Z6022 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2440,(R Z7628 u116 116),Z2440,Z2440⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z928,(R Z5089 u84 84),Z928,Z928⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6799,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z2677⟩,⟨⟨Z293,(R Z4170 u84 84),Z293,Z293⟩,⟨(R u71 Z1167 71),(R Z5257 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z6942,Z2151,Z2151⟩,(R u57 Z2941 57)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u30 Z1450 30),(R (R Z5523 u93 93) u100 100),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2295,Z7404,Z2295,Z2295⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z739 71),(R Z4908 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,(R Z6362 u28 28),Z1724,Z1724⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z7728 u116 116),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,(R (R Z5135 u84 84) u100 100),Z980,Z980⟩,⟨Z1977,(R Z6837 u116 116),Z1977,Z1977⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u71 Z322 71),Z4542,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1217,(R Z5320 u90 90),Z1217,Z1217⟩,⟨Z2196,(R Z7032 u116 116),Z2196,Z2196⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4815 u12 12) u76 76) u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1562,(R Z5678 u100 100),Z1562,Z1562⟩,⟨(R Z2346 u125 125),Z7490,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3353⟩,⟨⟨(R Z783 u12 12),(R Z4943 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1763,Z6602,Z1763,Z1763⟩,⟨(R u121 Z2547 121),Z7799,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3976 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5191 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z6866,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2830⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4737 u12 12) u76 76) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1305 30),(R (R Z5353 u90 90) u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2233,Z7145,Z2233,Z2233⟩,(R u121 Z3055 121)⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4840 u12 12) u76 76) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1603 u93 93),Z5777,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2407,(R Z7586 u116 116),Z2407,Z2407⟩,Z3412⟩,⟨⟨(R u1 Z814 1),(R Z4978 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u100 100),Z6724,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2612 u116 116),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R (R Z5075 u84 84) u90 90),Z909,Z909⟩,⟨(R Z1895 u53 53),Z6764,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R Z2664 u116 116)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4030 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5229 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z6898,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2869⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4765 u12 12) u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R Z5402 u90 90),Z1389,Z1389⟩,⟨(R Z2264 u12 12),(R Z7270 u116 116),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z707 7),(R (R Z4874 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z6086,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2446,(R Z7645 u28 28),Z2446,Z2446⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R (R Z5112 u84 84) u93 93),Z943,Z943⟩,⟨(R u104 Z1954 104),Z6809,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2681⟩,⟨⟨Z297,(R Z4200 u93 93),Z297,Z297⟩,⟨(R u71 Z1174 71),Z5272,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6964,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4791 u12 12) u76 76) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5550 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7421 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3318⟩,⟨⟨(R u71 Z746 71),(R Z4919 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1736,(R Z6410 u28 28),Z1736,Z1736⟩,⟨(R u104 Z2489 104),(R Z7741 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,(R Z5142 u84 84),Z989,Z989⟩,⟨(R u7 Z1995 7),(R Z6844 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u71 Z327 71),Z4594,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1228,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1228,Z1228⟩,⟨Z2209,Z7061,Z2209,Z2209⟩,(R u57 Z3020 57)⟩,⟨⟨Z599,(R (R (R Z4819 u12 12) u76 76) u93 93),Z599,Z599⟩,⟨Z1578,(R Z5686 u100 100),Z1578,Z1578⟩,⟨(R u126 Z2382 126),(R Z7510 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3372⟩,⟨⟨Z794,(R Z4950 u90 90),Z794,Z794⟩,⟨Z1770,(R Z6622 u116 116),Z1770,Z1770⟩,⟨Z2560,(R Z7813 u116 116),Z2560,Z2560⟩,Z3647⟩⟩,⟨⟨⟨Z141,(R (R (R Z3986 u12 12) u76 76) u90 90),Z141,Z141⟩,⟨(R u30 Z1090 30),(R (R Z5196 u90 90) u100 100),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u104 Z2070 104),(R Z6879 u116 116),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z2850⟩,⟨⟨(R u71 Z363 71),(R (R Z4742 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R Z5363 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2237,Z7155,Z2237,Z2237⟩,(R u121 Z3059 121)⟩,⟨⟨Z657,(R (R (R Z4844 u12 12) u76 76) u100 100),Z657,Z657⟩,⟨Z1614,Z5854,Z1614,Z1614⟩,⟨Z2426,(R Z7591 u28 28),Z2426,Z2426⟩,Z3422⟩,⟨⟨(R u65 Z843 65),Z5019,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,Z6732,Z1821,Z1821⟩,Z2623,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5080 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u117 Z1909 117),(R Z6783 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2669⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4082,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z5239,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),Z6910,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R Z5407 u90 90),Z1393,Z1393⟩,⟨Z2271,(R Z7288 u116 116),Z2271,Z2271⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z716 7),(R (R Z4884 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z6142,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2451,(R Z7693 u28 28),Z2451,Z2451⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),(R Z5119 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1960,(R Z6816 u116 116),Z1960,Z1960⟩,Z2685⟩,⟨⟨(R u7 Z308 7),(R Z4295 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1195,Z5292,Z1195,Z1195⟩,⟨Z2177,(R Z6990 u116 116),Z2177,Z2177⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4796 u12 12) u76 76) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5592 u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2330,(R Z7449 u28 28),Z2330,Z2330⟩,Z3323⟩,⟨⟨Z754,Z4927,Z754,Z754⟩,⟨Z1755,Z6502,Z1755,Z1755⟩,⟨(R Z2503 u128 128),(R Z7755 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R Z5178 u84 84),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6854 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u71 Z331 71),Z4650,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1232,(R (R Z5334 u90 90) u93 93),Z1232,Z1232⟩,⟨Z2220,Z7075,Z2220,Z2220⟩,(R u57 Z3030 57)⟩,⟨⟨Z621,(R (R (R Z4824 u12 12) u76 76) u93 93),Z621,Z621⟩,⟨Z1586,(R Z5695 u100 100),Z1586,Z1586⟩,⟨(R u126 Z2390 126),(R Z7523 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3378⟩,⟨⟨Z804,Z4965,Z804,Z804⟩,⟨Z1788,(R Z6694 u116 116),Z1788,Z1788⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7821 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3653⟩⟩,⟨⟨⟨Z164,(R (R (R Z3994 u12 12) u76 76) u93 93),Z164,Z164⟩,⟨Z1114,(R Z5202 u90 90),Z1114,Z1114⟩,⟨(R u104 (R Z2077 u100 100) 104),Z6885,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,(R u117 Z2854 117)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4748 u12 12) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1372,(R Z5370 u90 90),Z1372,Z1372⟩,⟨Z2241,(R Z7170 u116 116),Z2241,Z2241⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z679,(R (R Z4857 u12 12) u76 76),Z679,Z679⟩,⟨Z1638,Z5861,Z1638,Z1638⟩,⟨Z2430,(R Z7596 u28 28),Z2430,Z2430⟩,Z3428⟩,⟨⟨(R u65 Z851 65),(R (R Z5059 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1828,Z6740,Z1828,Z1828⟩,Z2637,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z866,(R Z5065 u84 84),Z866,Z866⟩,⟨(R Z1839 u40 40),Z6751,(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z2657⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4006 u12 12) u76 76),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1124 u94 94),(R Z5208 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 (R Z2082 u100 100) 104),Z6890,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,Z2859⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,(R Z5379 u90 90),Z1378,Z1378⟩,⟨Z2247,Z7220,Z2247,Z2247⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z693,(R (R Z4863 u12 12) u76 76),Z693,Z693⟩,⟨(R (R Z1656 u94 94) u128 128),Z5998,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2437,Z7614,Z2437,Z2437⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,(R (R Z5086 u84 84) u90 90),Z919,Z919⟩,⟨Z1931,Z6793,Z1931,Z1931⟩,Z2674⟩,⟨⟨Z271,(R (R Z4136 u84 84) u93 93),Z271,Z271⟩,⟨(R u71 Z1161 71),(R Z5248 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z6936 u28 28),Z2136,Z2136⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4784 u12 12) u76 76) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5518 u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z7322 u28 28),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3256⟩,⟨⟨(R u7 Z725 7),(R Z4904 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1713,Z6266,Z1713,Z1713⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7710 u116 116),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R (R Z5128 u84 84) u100 100),Z974,Z974⟩,⟨(R u104 Z1966 104),Z6831,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u117 Z2758 117)⟩,⟨⟨(R u71 Z319 71),(R Z4403 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1207,Z5306,Z1207,Z1207⟩,⟨Z2187,(R Z7014 u116 116),Z2187,Z2187⟩,(R u121 Z2963 121)⟩,⟨⟨Z535,(R (R Z4812 u12 12) u76 76),Z535,Z535⟩,⟨Z1554,(R Z5670 u100 100),Z1554,Z1554⟩,⟨(R Z2342 u125 125),Z7468,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3341⟩,⟨⟨(R Z779 u12 12),(R (R Z4940 u90 90) u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1760 u100 100),(R (R Z6562 u28 28) u116 116),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2541 121),Z7769,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3899,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5185 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2019 71),Z6862,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R Z5349 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2228,(R Z7126 u116 116),Z2228,Z2228⟩,(R u121 Z3046 121)⟩,⟨⟨Z647,(R (R Z4836 u12 12) u76 76),Z647,Z647⟩,⟨(R Z1600 u93 93),Z5753,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2401,(R Z7568 u28 28),Z2401,Z2401⟩,Z3386⟩,⟨⟨(R Z809 u76 76),(R Z4973 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1808,Z6718,Z1808,Z1808⟩,⟨(R Z2608 u116 116),(R Z7849 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R Z5070 u84 84),Z882,Z882⟩,⟨Z1873,Z6760,Z1873,Z1873⟩,(R Z2661 u116 116)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4020 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R Z5223 u93 93) u100 100),Z1129,Z1129⟩,⟨(R u57 Z2093 57),Z6894,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u117 Z2865 117)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,(R Z5397 u90 90),Z1385,Z1385⟩,⟨Z2254,(R Z7253 u28 28),Z2254,Z2254⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z703 u94 94),(R (R Z4868 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1666 1),Z6030,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2441,(R Z7633 u28 28),Z2441,Z2441⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3822,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,(R Z5101 u84 84),Z938,Z938⟩,⟨(R u104 Z1951 104),(R Z6804 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2678⟩,⟨⟨Z294,(R Z4182 u84 84),Z294,Z294⟩,⟨(R u71 Z1169 71),Z5258,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6957 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4788 u12 12) u76 76) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1461,(R (R Z5525 u93 93) u100 100),Z1461,Z1461⟩,⟨Z2310,Z7412,Z2310,Z2310⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z740 71),(R Z4915 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1726,Z6370,Z1726,Z1726⟩,⟨(R u104 Z2482 104),(R Z7734 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,(R (R Z5136 u84 84) u100 100),Z982,Z982⟩,⟨(R u7 Z1990 7),(R Z6840 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u71 Z324 71),Z4554,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,(R Z5322 u90 90),Z1222,Z1222⟩,⟨Z2198,Z7046,Z2198,Z2198⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4816 u12 12) u76 76) u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1563,(R Z5679 u100 100),Z1563,Z1563⟩,⟨(R Z2347 u125 125),(R Z7491 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3355⟩,⟨⟨(R Z784 u12 12),(R Z4945 u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1764 u100 100),Z6606,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2548 121),Z7800,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z5193 u90 90),Z1079,Z1079⟩,⟨(R u104 Z2058 104),(R Z6867 u116 116),(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R Z2847 u53 53)⟩,⟨⟨(R u7 Z342 7),(R (R Z4738 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5354 u90 90) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2234,Z7148,Z2234,Z2234⟩,(R u121 Z3056 121)⟩,⟨⟨Z652,(R (R (R Z4841 u12 12) u76 76) u100 100),Z652,Z652⟩,⟨Z1604,Z5782,Z1604,Z1604⟩,⟨Z2413,(R Z7588 u28 28),Z2413,Z2413⟩,Z3413⟩,⟨⟨(R u1 Z817 1),Z4989,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u100 100),Z6727,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2613,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5076 u84 84) u90 90) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1897 u53 53),Z6772,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2665⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4038 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5230 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z6899 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2876⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R Z5403 u90 90),Z1390,Z1390⟩,⟨(R Z2266 u12 12),Z7274,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3211⟩,⟨⟨(R u7 Z710 7),(R (R Z4875 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R Z6094 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2448,(R (R Z7650 u28 28) u116 116),Z2448,Z2448⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,(R (R Z5114 u84 84) u93 93),Z958,Z958⟩,⟨Z1955,Z6810,Z1955,Z1955⟩,Z2682⟩,⟨⟨(R u7 Z304 7),Z4230,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),Z5274,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,(R Z6969 u116 116),Z2171,Z2171⟩,(R u121 Z2951 121)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4792 u12 12) u76 76) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5571 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7427,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3319⟩,⟨⟨(R u71 Z748 71),(R Z4921 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z6422,Z1743,Z1743⟩,⟨(R u104 Z2491 104),(R (R Z7746 u28 28) u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z992 u28 28),(R Z5151 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1996 7),(R Z6845 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R u71 Z328 71),Z4602,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),(R (R Z5329 u90 90) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2210,Z7064,Z2210,Z2210⟩,(R u57 Z3021 57)⟩,⟨⟨Z609,(R (R (R Z4820 u12 12) u76 76) u93 93),Z609,Z609⟩,⟨Z1579,(R Z5691 u100 100),Z1579,Z1579⟩,⟨(R u126 Z2384 126),(R Z7512 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3373⟩,⟨⟨Z798,(R Z4951 u90 90),Z798,Z798⟩,⟨Z1771,Z6626,Z1771,Z1771⟩,⟨Z2576,(R Z7815 u116 116),Z2576,Z2576⟩,Z3649⟩⟩,⟨⟨⟨Z160,(R (R (R Z3988 u12 12) u76 76) u90 90),Z160,Z160⟩,⟨Z1103,(R Z5197 u90 90),Z1103,Z1103⟩,⟨(R u104 Z2071 104),(R Z6881 u116 116),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R Z2851 u53 53)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4743 u12 12) u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1368,(R Z5364 u90 90),Z1368,Z1368⟩,⟨Z2238,(R Z7156 u116 116),Z2238,Z2238⟩,(R u121 Z3060 121)⟩,⟨⟨Z663,(R (R (R Z4846 u12 12) u76 76) u100 100),Z663,Z663⟩,⟨(R u30 Z1620 30),Z5855,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2427,(R Z7593 u28 28),Z2427,Z2427⟩,Z3424⟩,⟨⟨(R u65 Z845 65),Z5037,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,Z6733,Z1822,Z1822⟩,Z2632,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R (R Z5081 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u117 Z1911 117),Z6785,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2670⟩,⟨⟨Z247,Z4090,Z247,Z247⟩,⟨(R u7 Z1146 7),Z5241,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),(R Z6922 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z436,(R (R Z4774 u12 12) u76 76),Z436,Z436⟩,⟨Z1427,(R Z5411 u90 90),Z1427,Z1427⟩,⟨Z2274,(R Z7297 u28 28),Z2274,Z2274⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z719 7),(R (R Z4887 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z6202,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2452,(R (R Z7695 u28 28) u116 116),Z2452,Z2452⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z968 u84 84),(R Z5121 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1961 104),(R Z6819 u28 28),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z2686⟩,⟨⟨(R u7 Z315 7),(R Z4314 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1197,Z5297,Z1197,Z1197⟩,⟨Z2180,(R Z6993 u28 28),Z2180,Z2180⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4797 u12 12) u76 76) u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5595 u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2332,(R Z7450 u28 28),Z2332,Z2332⟩,Z3326⟩,⟨⟨Z758,Z4931,Z758,Z758⟩,⟨Z1756,Z6506,Z1756,Z1756⟩,⟨Z2507,(R (R Z7757 u28 28) u116 116),Z2507,Z2507⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1046 u53 53),(R Z5180 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6856,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z332 71),Z4654,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1233 u84 84),(R (R Z5337 u90 90) u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2222,Z7078,Z2222,Z2222⟩,(R u57 Z3031 57)⟩,⟨⟨Z625,(R (R (R Z4825 u12 12) u76 76) u93 93),Z625,Z625⟩,⟨Z1588,(R Z5696 u100 100),Z1588,Z1588⟩,⟨(R u126 Z2391 126),(R Z7524 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3380⟩,⟨⟨(R Z805 u76 76),(R Z4966 u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1789,Z6698,Z1789,Z1789⟩,⟨(R (R Z2586 u54 54) u58 58),Z7827,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3656⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z3996 u12 12) u76 76) u93 93),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1115,(R Z5203 u90 90),Z1115,Z1115⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6886,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,(R u117 Z2855 117)⟩,⟨⟨(R u71 Z368 71),(R (R Z4749 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1373,(R Z5372 u90 90),Z1373,Z1373⟩,⟨Z2242,(R Z7192 u28 28),Z2242,Z2242⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z680,(R (R Z4859 u12 12) u76 76),Z680,Z680⟩,⟨Z1640,Z5866,Z1640,Z1640⟩,⟨Z2431,(R Z7603 u116 116),Z2431,Z2431⟩,Z3430⟩,⟨⟨(R u65 Z853 65),(R Z5060 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1832,Z6741,Z1832,Z1832⟩,Z2651,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,(R Z5066 u84 84),Z875,Z875⟩,⟨(R Z1840 u40 40),(R Z6754 u28 28),(R Z1840 u40 40),(R Z1840 u40 40)⟩,Z2658⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4010 u12 12) u76 76),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1126 u94 94),Z5216,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,(R Z6891 u28 28),Z2083,Z2083⟩,Z2860⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R Z5381 u90 90),Z1379,Z1379⟩,⟨Z2248,(R Z7225 u116 116),Z2248,Z2248⟩,(R Z3120 u128 128)⟩,⟨⟨(R Z699 u94 94),(R (R Z4865 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6002,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2438,(R Z7616 u116 116),Z2438,Z2438⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3784,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,(R (R Z5087 u84 84) u90 90),Z922,Z922⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6795,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z2675⟩,⟨⟨Z287,(R Z4138 u84 84),Z287,Z287⟩,⟨(R u71 Z1163 71),(R Z5251 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2140,Z6937,Z2140,Z2140⟩,(R u57 Z2939 57)⟩,⟨⟨Z473,(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),Z473,Z473⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5519 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7370,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3257⟩,⟨⟨(R u71 Z733 71),(R (R Z4905 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1714,Z6318,Z1714,Z1714⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z7714,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,(R (R Z5132 u84 84) u100 100),Z976,Z976⟩,⟨Z1968,Z6832,Z1968,Z1968⟩,(R u117 Z2761 117)⟩,⟨⟨(R u71 Z320 71),(R Z4473 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,(R (R Z5313 u90 90) u93 93),Z1210,Z1210⟩,⟨Z2189,Z7018,Z2189,Z2189⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z538,(R (R (R Z4813 u12 12) u76 76) u93 93),Z538,Z538⟩,⟨Z1557,(R Z5672 u100 100),Z1557,Z1557⟩,⟨(R Z2344 u125 125),(R Z7472 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3351⟩,⟨⟨(R Z780 u12 12),(R Z4941 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1761 u100 100),Z6570,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2542 121),Z7778,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3931,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5186 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2021 71),Z6863,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z4734 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z5350 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,(R Z7133 u28 28),Z2230,Z2230⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z649 u93 93),(R (R Z4837 u12 12) u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1601 u93 93),Z5754,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2402,(R Z7578 u28 28),Z2402,Z2402⟩,Z3388⟩,⟨⟨(R Z810 u76 76),(R Z4974 u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1813 u100 100),Z6720,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2610 u116 116),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z887,(R Z5072 u84 84),Z887,Z887⟩,⟨Z1893,Z6761,Z1893,Z1893⟩,(R Z2662 u116 116)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4022 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5224 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z6895,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u117 Z2866 117)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,(R Z5398 u90 90),Z1386,Z1386⟩,⟨Z2256,(R (R Z7255 u28 28) u116 116),Z2256,Z2256⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z704 u94 94),(R (R Z4869 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1672 1),Z6070,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2443,(R Z7641 u116 116),Z2443,Z2443⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R (R Z5102 u84 84) u93 93),Z940,Z940⟩,⟨(R u104 Z1952 104),Z6807,(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z2679⟩,⟨⟨Z295,(R Z4187 u84 84),Z295,Z295⟩,⟨(R u71 Z1171 71),Z5267,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6960,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z2946 57)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4789 u12 12) u76 76) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5541 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7413 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z742 71),(R Z4916 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,Z6374,Z1729,Z1729⟩,⟨(R u104 Z2485 104),(R Z7738 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,(R (R Z5137 u84 84) u100 100),Z983,Z983⟩,⟨(R u7 Z1992 7),(R Z6841 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u71 Z325 71),Z4562,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1223,(R Z5324 u90 90),Z1223,Z1223⟩,⟨Z2207,(R Z7058 u28 28),Z2207,Z2207⟩,Z3018⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4817 u12 12) u76 76) u93 93),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1566,(R Z5680 u100 100),Z1566,Z1566⟩,⟨(R u126 Z2377 126),(R Z7499 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3357⟩,⟨⟨Z787,(R Z4946 u90 90),Z787,Z787⟩,⟨Z1765,Z6614,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7801 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3982 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R Z5194 u90 90) u93 93),Z1082,Z1082⟩,⟨(R u104 Z2059 104),Z6870,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R Z2848 u53 53)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R (R Z5358 u90 90) u100 100),Z1341,Z1341⟩,⟨Z2235,(R Z7150 u116 116),Z2235,Z2235⟩,(R u121 Z3057 121)⟩,⟨⟨Z653,(R (R (R Z4842 u12 12) u76 76) u100 100),Z653,Z653⟩,⟨(R Z1605 u93 93),Z5800,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2423,(R Z7589 u28 28),Z2423,Z2423⟩,Z3415⟩,⟨⟨(R u1 Z823 1),Z4990,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,(R Z6729 u116 116),Z1817,Z1817⟩,Z2619,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5077 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u117 Z1900 117),Z6780,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2667⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4042 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5234 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z6900,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2878⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,(R Z5405 u90 90),Z1391,Z1391⟩,⟨(R Z2267 u12 12),Z7275,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3230⟩,⟨⟨(R u7 Z713 7),(R (R Z4876 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),Z6114,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2449,(R Z7689 u28 28),Z2449,Z2449⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R (R Z5115 u84 84) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1957,Z6811,Z1957,Z1957⟩,Z2683⟩,⟨⟨(R u7 Z305 7),(R (R Z4260 u90 90) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,Z5276,Z1182,Z1182⟩,⟨Z2173,(R Z6972 u28 28),Z2173,Z2173⟩,(R u121 Z2952 121)⟩,⟨⟨Z493,(R (R (R Z4793 u12 12) u76 76) u90 90),Z493,Z493⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5576 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2323,Z7437,Z2323,Z2323⟩,Z3321⟩,⟨⟨(R u71 Z749 71),(R Z4923 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R Z6442 u116 116),Z1744,Z1744⟩,⟨(R u104 Z2495 104),(R Z7750 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5155 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u71 Z329 71),Z4614,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1230 u84 84),(R (R Z5330 u90 90) u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2216,(R Z7072 u28 28),Z2216,Z2216⟩,(R u57 Z3022 57)⟩,⟨⟨Z615,(R (R (R Z4821 u12 12) u76 76) u93 93),Z615,Z615⟩,⟨Z1584,(R Z5692 u100 100),Z1584,Z1584⟩,⟨(R u126 Z2386 126),Z7514,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3375⟩,⟨⟨Z799,(R Z4952 u93 93),Z799,Z799⟩,⟨Z1773,Z6638,Z1773,Z1773⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7817 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3651⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z3990 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1105,(R Z5198 u90 90),Z1105,Z1105⟩,⟨(R u104 Z2072 104),(R Z6883 u116 116),(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u117 Z2852 117)⟩,⟨⟨(R u71 Z365 71),(R (R Z4745 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1369,(R Z5365 u90 90),Z1369,Z1369⟩,⟨Z2239,Z7167,Z2239,Z2239⟩,Z3071⟩,⟨⟨(R u30 Z666 30),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5856,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2428,(R Z7594 u28 28),Z2428,Z2428⟩,Z3425⟩,⟨⟨(R u65 Z847 65),Z5049,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1826,Z6735,Z1826,Z1826⟩,Z2633,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5082 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),Z6786,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2671⟩,⟨⟨Z268,Z4098,Z268,Z268⟩,⟨(R u7 Z1148 7),Z5244,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z6923,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨⟨Z440,(R (R Z4778 u12 12) u76 76),Z440,Z440⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5415 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2280,Z7298,Z2280,Z2280⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z720 7),(R (R Z4888 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z6206,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2453,(R Z7703 u116 116),Z2453,Z2453⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R Z5124 u84 84),Z969,Z969⟩,⟨(R u104 Z1962 104),Z6822,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u117 Z2748 117)⟩,⟨⟨(R u7 Z316 7),Z4318,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1200,Z5298,Z1200,Z1200⟩,⟨Z2183,(R Z6994 u28 28),Z2183,Z2183⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4798 u12 12) u76 76) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5664 u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2334,(R (R Z7451 u28 28) u116 116),Z2334,Z2334⟩,Z3335⟩,⟨⟨Z761,(R Z4937 u90 90),Z761,Z761⟩,⟨Z1757,(R Z6538 u28 28),Z1757,Z1757⟩,⟨(R u57 Z2509 57),(R (R Z7764 u28 28) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3610⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨(R Z1047 u53 53),(R Z5181 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6859,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z333 71),Z4666,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1234 u84 84),(R (R Z5338 u90 90) u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2223,Z7096,Z2223,Z2223⟩,(R u57 Z3032 57)⟩,⟨⟨Z629,(R (R (R Z4826 u12 12) u76 76) u100 100),Z629,Z629⟩,⟨Z1589,(R Z5699 u100 100),Z1589,Z1589⟩,⟨(R u126 Z2393 126),(R Z7527 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3382⟩,⟨⟨(R Z806 u76 76),(R Z4968 u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1790,Z6713,Z1790,Z1790⟩,⟨Z2596,(R Z7828 u116 116),Z2596,Z2596⟩,Z3658⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z3998 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1118,(R Z5205 u90 90),Z1118,Z1118⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6887,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,Z2856⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4750 u12 12) u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1374,(R Z5375 u90 90),Z1374,Z1374⟩,⟨Z2243,Z7195,Z2243,Z2243⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z683,(R (R Z4860 u12 12) u76 76),Z683,Z683⟩,⟨Z1649,Z5958,Z1649,Z1649⟩,⟨Z2433,Z7605,Z2433,Z2433⟩,Z3441⟩,⟨⟨(R u65 Z854 65),(R (R Z5061 u84 84) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,Z6744,Z1833,Z1833⟩,Z2652,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3752,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,(R Z5067 u84 84),Z877,Z877⟩,⟨(R Z1844 u40 40),Z6756,(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z2659⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4012 u12 12) u76 76),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1127 u94 94),Z5221,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2086 57),Z6892,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u117 Z2862 117)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,(R Z5383 u90 90),Z1381,Z1381⟩,⟨Z2250,(R Z7246 u116 116),Z2250,Z2250⟩,(R Z3121 u116 116)⟩,⟨⟨(R Z701 u94 94),(R (R Z4866 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1659,Z6014,Z1659,Z1659⟩,⟨Z2439,Z7627,Z2439,Z2439⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R (R Z5088 u84 84) u93 93),Z926,Z926⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6796 u28 28),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z2676⟩,⟨⟨Z289,(R Z4154 u84 84),Z289,Z289⟩,⟨(R u71 Z1165 71),(R Z5255 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,Z6939,Z2145,Z2145⟩,(R u57 Z2940 57)⟩,⟨⟨Z484,(R (R (R Z4786 u12 12) u76 76) u90 90),Z484,Z484⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5522 u93 93) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7392,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z736 71),(R (R Z4907 u84 84) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1723,Z6322,Z1723,Z1723⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z7716 u116 116),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z977,(R (R Z5133 u84 84) u100 100),Z977,Z977⟩,⟨Z1975,Z6835,Z1975,Z1975⟩,(R u117 Z2764 117)⟩,⟨⟨(R u71 Z321 71),(R Z4494 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,(R Z5318 u90 90),Z1212,Z1212⟩,⟨Z2194,(R Z7020 u116 116),Z2194,Z2194⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z540 u76 76),(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1560,(R Z5673 u100 100),Z1560,Z1560⟩,⟨(R Z2345 u125 125),Z7483,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3352⟩,⟨⟨(R Z781 u12 12),(R Z4942 u90 90),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1762 u100 100),Z6586,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7780 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3974 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R Z5190 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z6865,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2825⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5352 u90 90) u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2232,(R (R Z7135 u28 28) u116 116),Z2232,Z2232⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4839 u12 12) u76 76) u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1602 u93 93),Z5772,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2404,Z7579,Z2404,Z2404⟩,Z3390⟩,⟨⟨Z811,(R Z4976 u93 93),Z811,Z811⟩,⟨(R Z1814 u100 100),(R Z6721 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2611,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R (R (R Z5074 u84 84) u90 90) u93 93),Z897,Z897⟩,⟨(R Z1894 u53 53),(R Z6762 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R Z2663 u116 116)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4026 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5225 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z6897,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2868⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,(R Z5400 u90 90),Z1388,Z1388⟩,⟨Z2259,Z7265,Z2259,Z2259⟩,(R u126 Z3207 126)⟩,⟨⟨Z705,(R (R Z4871 u12 12) u76 76),Z705,Z705⟩,⟨(R u65 Z1689 65),Z6074,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2444,(R Z7644 u28 28),Z2444,Z2444⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,(R (R (R Z5103 u84 84) u93 93) u100 100),Z942,Z942⟩,⟨(R u104 Z1953 104),(R Z6808 u28 28),(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z2680⟩,⟨⟨Z296,(R Z4192 u90 90),Z296,Z296⟩,⟨(R u71 Z1172 71),Z5271,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2160 u58 58),(R Z6961 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4790 u12 12) u76 76) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5544 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7416,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3317⟩,⟨⟨(R u71 Z745 71),(R Z4918 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,(R Z6394 u116 116),Z1734,Z1734⟩,⟨Z2487,(R (R Z7739 u28 28) u116 116),Z2487,Z2487⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z986,(R Z5138 u84 84),Z986,Z986⟩,⟨(R u7 Z1993 7),(R Z6842 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u71 Z326 71),Z4582,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1224,(R (R Z5327 u90 90) u93 93),Z1224,Z1224⟩,⟨Z2208,Z7059,Z2208,Z2208⟩,(R u57 Z3019 57)⟩,⟨⟨Z545,(R (R (R Z4818 u12 12) u76 76) u93 93),Z545,Z545⟩,⟨Z1574,(R Z5682 u100 100),Z1574,Z1574⟩,⟨(R u126 Z2380 126),(R Z7502 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3359⟩,⟨⟨Z788,(R Z4949 u90 90),Z788,Z788⟩,⟨Z1767,Z6618,Z1767,Z1767⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7812,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3985 u12 12) u76 76) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R Z5195 u90 90),Z1088,Z1088⟩,⟨(R u104 Z2064 104),Z6878,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R Z2849 u53 53)⟩,⟨⟨(R u71 Z362 71),(R (R Z4741 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R (R Z5360 u90 90) u100 100),Z1358,Z1358⟩,⟨Z2236,Z7154,Z2236,Z2236⟩,(R u121 Z3058 121)⟩,⟨⟨Z654,(R (R (R Z4843 u12 12) u76 76) u100 100),Z654,Z654⟩,⟨Z1606,Z5846,Z1606,Z1606⟩,⟨Z2425,(R Z7590 u28 28),Z2425,Z2425⟩,Z3420⟩,⟨⟨(R u65 Z840 65),Z5007,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,Z6731,Z1820,Z1820⟩,Z2620,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R (R Z5078 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u117 Z1905 117),Z6782,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2668⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4046 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),Z5237,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),(R Z6907 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2885⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,(R Z5406 u90 90),Z1392,Z1392⟩,⟨Z2269,(R Z7276 u116 116),Z2269,Z2269⟩,Z3231⟩,⟨⟨(R u7 Z714 7),(R (R Z4882 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),Z6138,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2450,(R Z7690 u28 28),Z2450,Z2450⟩,Z3503⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨(R Z966 u84 84),(R Z5117 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1959,Z6814,Z1959,Z1959⟩,Z2684⟩,⟨⟨(R u7 Z306 7),(R Z4272 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1193,Z5289,Z1193,Z1193⟩,⟨Z2175,(R Z6980 u116 116),Z2175,Z2175⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5585 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2325,(R Z7442 u116 116),Z2325,Z2325⟩,Z3322⟩,⟨⟨(R u71 Z751 71),(R Z4925 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z6462,Z1746,Z1746⟩,⟨(R u104 Z2498 104),(R (R Z7752 u28 28) u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,(R Z5172 u84 84),Z1025,Z1025⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6849,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u71 Z330 71),Z4619,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1231 u84 84),(R (R Z5331 u90 90) u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2217,Z7073,Z2217,Z2217⟩,(R u57 Z3029 57)⟩,⟨⟨Z620,(R (R (R Z4823 u12 12) u76 76) u93 93),Z620,Z620⟩,⟨Z1585,(R Z5693 u100 100),Z1585,Z1585⟩,⟨(R u126 Z2388 126),(R Z7520 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3376⟩,⟨⟨Z800,Z4953,Z800,Z800⟩,⟨Z1787,(R Z6646 u116 116),Z1787,Z1787⟩,⟨(R (R Z2582 u54 54) u58 58),Z7819,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3652⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z3993 u12 12) u76 76) u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1108,(R Z5201 u90 90),Z1108,Z1108⟩,⟨(R u104 Z2076 104),Z6884,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u117 Z2853 117)⟩,⟨⟨(R u71 Z366 71),(R (R Z4746 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1370,(R Z5366 u90 90),Z1370,Z1370⟩,⟨Z2240,(R Z7168 u116 116),Z2240,Z2240⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u30 Z669 30),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1637,Z5860,Z1637,Z1637⟩,⟨Z2429,(R (R Z7595 u28 28) u116 116),Z2429,Z2429⟩,Z3427⟩,⟨⟨(R u65 Z849 65),(R (R Z5057 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,Z6737,Z1827,Z1827⟩,Z2635,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R (R Z5083 u84 84) u90 90),Z917,Z917⟩,⟨Z1919,Z6789,Z1919,Z1919⟩,Z2672⟩,⟨⟨Z269,(R (R Z4126 u84 84) u90 90),Z269,Z269⟩,⟨(R u7 Z1149 7),Z5245,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z6925,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u104 Z2914 104)⟩,⟨⟨Z459,(R (R Z4781 u12 12) u76 76),Z459,Z459⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5416 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2289 u100 100),Z7300,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3254⟩,⟨⟨(R u7 Z722 7),(R (R Z4892 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z6218,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,Z7705,Z2454,Z2454⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,(R Z5126 u84 84),Z971,Z971⟩,⟨(R u104 Z1963 104),(R Z6829 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u117 Z2749 117)⟩,⟨⟨(R u7 Z317 7),Z4362,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1203,Z5300,Z1203,Z1203⟩,⟨Z2185,(R (R Z6999 u28 28) u116 116),Z2185,Z2185⟩,(R u121 Z2961 121)⟩,⟨⟨Z519,(R (R (R Z4799 u12 12) u76 76) u93 93),Z519,Z519⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5665 u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2336,Z7461,Z2336,Z2336⟩,Z3337⟩,⟨⟨Z773,(R (R Z4938 u90 90) u93 93),Z773,Z773⟩,⟨Z1758,(R Z6542 u28 28),Z1758,Z1758⟩,⟨(R u121 Z2535 121),(R (R Z7766 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3611⟩⟩,⟨⟨⟨Z88,(R (R Z3895 u12 12) u76 76),Z88,Z88⟩,⟨(R Z1049 u53 53),(R Z5182 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2016 71),Z6860,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z2813 126)⟩,⟨⟨Z334,Z4670,Z334,Z334⟩,⟨(R u57 Z1239 57),(R (R Z5339 u90 90) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,(R Z7097 u28 28),Z2224,Z2224⟩,(R u57 Z3033 57)⟩,⟨⟨Z632,(R (R Z4828 u12 12) u76 76),Z632,Z632⟩,⟨Z1597,(R Z5700 u100 100),Z1597,Z1597⟩,⟨(R u126 Z2394 126),(R (R Z7529 u28 28) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3384⟩,⟨⟨(R Z807 u76 76),(R Z4969 u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1791,Z6715,Z1791,Z1791⟩,⟨Z2605,(R Z7830 u116 116),Z2605,Z2605⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4002 u12 12) u76 76) u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1121,(R Z5206 u90 90),Z1121,Z1121⟩,⟨(R u104 Z2080 104),Z6888,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z2857⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1375,(R Z5376 u90 90),Z1375,Z1375⟩,⟨Z2244,Z7216,Z2244,Z2244⟩,Z3107⟩,⟨⟨Z689,(R (R Z4861 u12 12) u76 76),Z689,Z689⟩,⟨(R (R Z1654 u94 94) u128 128),Z5962,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2434,Z7609,Z2434,Z2434⟩,Z3443⟩,⟨⟨(R u65 Z856 65),(R Z5062 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,Z6745,Z1834,Z1834⟩,Z2655,Z3729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29750 ok29750)
