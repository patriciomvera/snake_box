import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s42484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 8191327243009885143088) (lf 57349)) (node (lf 11476983971) (lf 12214255640) (lf 11476983971) (lf 11476983971)) (node (lf 13758931139) (lf 136353669906516) (lf 13758931139) (lf 13758931139)) (node (lf 53332690018385) (lf 1103492972534120516) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9740061023700435124228) (lf 3285391) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288703019) (lf 125354795368476) (lf 3288703019) (lf 3288703019)) (node (lf 114912724082885) (lf 8486367067296275890234) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355549855972) (lf 7305703361494888349704) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1187977) (lf 116553870016519) (lf 1187977) (lf 1187977)) (node (lf 132503030849709) (lf 102263037575208) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948497) (lf 8855464099248444571744) (lf 16174948497) (lf 16174948497)) (node (lf 1859763) (lf 6125057704176870785044) (lf 1859763) (lf 1859763))) (node (node (lf 10671595675) (lf 1026920779659116598) (lf 10671595675) (lf 10671595675)) (node (lf 532525) (lf 8855401020266358947884) (lf 532525) (lf 532525)) (node (lf 66526426882133) (lf 1103489670912180246) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 6125057707475405668378) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204357) (lf 3490125) (lf 972888582535184458) (lf 1204357)) (node (lf 125355869642914) (lf 1080969471201902616) (lf 125355869642914) (lf 125355869642914)) (node (lf 1630279) (lf 15301689444) (lf 1630279) (lf 1630279)) (node (lf 6913024067) (lf 1103512765085892696) (lf 6913024067) (lf 6913024067))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 8265006121918684200988) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 9150539929242110165056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856929895) (lf 6051198665889813790732) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013756563) (lf 1116987274648551468) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 1117010363385823272) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 1080990362862747750) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 891813891221798932) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572230797) (lf 1026926274868150279) (lf 121506572230797) (lf 121506572230797)) (node (lf 69823216672799) (lf 102266795671606) (lf 69823216672799) (lf 69823216672799)) (node (lf 136904298930391) (lf 1103490771363348516) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326231) (lf 7010528450110397169700) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 1026943867054456856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13356277897) (lf 8486340043499488362550) (lf 13356277897) (lf 13356277897)) (node (lf 130307497435301) (lf 6124994647185017716744) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 385035) (lf 9060728843) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 1008900880973791272) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 1035940072937799756) (lf 14966989007) (lf 14966989007)) (node (lf 131957436039342) (lf 6493929530858903093260) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 954848892909928580) (lf 14362402902) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322647) (lf 125355869110316) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232775721031) (lf 1103496267042521096) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007261) (lf 6272631657866327261206) (lf 2007261) (lf 2007261))) (node (node (lf 1826975) (lf 1035951068658057312) (lf 1826975) (lf 1826975)) (node (lf 860289795624386718) (lf 123157785346106) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122060556353690) (lf 1103512761730449446) (lf 122060556353690) (lf 122060556353690)) (node (lf 3211559) (lf 8191327236412815376420) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3457381) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 85770363011100) (lf 1400875) (lf 1400875)) (node (lf 972891882010476680) (lf 963870384271835190) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 131407143526599) (lf 7674584199774221926408) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695879) (lf 136348502523928) (lf 1695879) (lf 1695879)) (node (lf 26941189365801) (lf 16643981352) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396716465226540220432) (lf 1117009263874359380) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507057660081) (lf 936849886958714892) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963857191810515078) (lf 16107233392) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228341787) (lf 8486340038001930223660) (lf 4228341787) (lf 4228341787)) (node (lf 135804250415255) (lf 1103472078591655956) (lf 135804250415255) (lf 135804250415255)) (node (lf 3350935) (lf 828759098526138390) (lf 3350935) (lf 3350935))) (node (node (lf 123158188507292) (lf 1116978477548142616) (lf 123158188507292) (lf 123158188507292)) (node (lf 15235326147) (lf 12885934144) (lf 15235326147) (lf 15235326147)) (node (lf 53332690001951) (lf 1103503966308384816) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178801) (lf 7969930279830390702118) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548869) (lf 3227975) (lf 972881985465417790) (lf 548869)) (node (lf 15235113123) (lf 14227767320) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 126458199326806) (lf 125908377182403) (lf 125908377182403)) (node (lf 193520556769360) (lf 1103512763743715396) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 3020251149) (lf 136349911810076) (lf 3020251149) (lf 3020251149)) (node (lf 130305886871749) (lf 8412724206189379584058) (lf 130305886871749) (lf 130305886871749)) (node (lf 1630363545429098538) (lf 891813890416492552) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14027202705) (lf 123154362794024) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833297) (lf 1008918473160097832) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 1035951068054077536) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 6494001592850987663380) (lf 2007269) (lf 2007269))) (node (node (lf 12550660251) (lf 1116992772206690358) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244535) (lf 1008900882987483180) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426882073) (lf 1103500666028621846) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244303) (lf 7674611231267590848538) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3342673) (lf 999913478834339920) (lf 1204359)) (node (lf 125355869642884) (lf 1026937269984591896) (lf 125355869642884) (lf 125355869642884)) (node (lf 12027736550504384708614) (lf 15435907174) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369789603) (lf 6124949611188743929864) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552868493) (lf 3187075) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 8486466129995403804700) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 9150548936441364922432) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574823) (lf 828743704692031500) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46730922074131) (lf 12483354682) (lf 46730922074131) (lf 46730922074131)) (node (lf 1499191) (lf 126450951569448) (lf 1499191) (lf 1499191)) (node (lf 12544182333624451366932) (lf 1103463281693196296) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577781975) (lf 1071957876316946452) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572181645) (lf 954875280248963148) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691405495) (lf 117659958689846) (lf 106115691405495) (lf 106115691405495)) (node (lf 16711885013) (lf 1103503965503078436) (lf 16711885013) (lf 16711885013)) (node (lf 3162395) (lf 7305703376888051138596) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630618117) (lf 3277151) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 125352782102552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564253833) (lf 7822284278442500816950) (lf 14564253833) (lf 14564253833)) (node (lf 61029808136231) (lf 7969669054559328321544) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647215) (lf 196619) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 94566456066088) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 8855401042256591503444) (lf 16040714443) (lf 16040714443)) (node (lf 62129856716849) (lf 7453178237092054122508) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 30238650343447) (lf 15033491552) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 136350985551916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641470535) (lf 1103463281961631756) (lf 52232641470535) (lf 52232641470535)) (node (lf 1720444884563640414) (lf 8781388851895389683734) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12819095703) (lf 1035953267681312868) (lf 12819095703) (lf 12819095703)) (node (lf 12953575609) (lf 131953878499386) (lf 12953575609) (lf 12953575609)) (node (lf 1843421) (lf 1103490771766001706) (lf 1843421) (lf 1843421)) (node (lf 3326247) (lf 7305703377987562766374) (lf 3326247) (lf 3326247)))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 7822194192156302082076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175328513094792527882) (lf 1008906380545622070) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 135805189808295) (lf 6494001586253917896712) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7600842271574581133446) (lf 10470121500) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 954863182198259752) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178595533) (lf 1117009264277127252) (lf 132505178595533) (lf 132505178595533)) (node (lf 974931) (lf 6124994653782087483412) (lf 974931) (lf 974931))) (node (node (lf 13745439023113) (lf 16644104312) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276715) (lf 7822284272944942678060) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804653068487) (lf 1103486372243030036) (lf 135804653068487) (lf 135804653068487)) (node (lf 3547567) (lf 891813891356016662) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 819749693805658136) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 125358016593996) (lf 14161633475) (lf 14161633475)) (node (lf 12913153249393488019486) (lf 134703463465030) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326257) (lf 7674638261661448142890) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 286731) (lf 3162443) (lf 936856486981271620) (lf 286731)) (node (lf 55528357437477) (lf 15435874328) (lf 55528357437477) (lf 55528357437477)) (node (lf 15369674949) (lf 14362329174) (lf 15369674949) (lf 15369674949)) (node (lf 15101305049) (lf 1103512763877933126) (lf 15101305049) (lf 15101305049))) (node (node (lf 614411) (lf 3506545) (lf 614411) (lf 614411)) (node (lf 3020201997) (lf 7896026204447548293148) (lf 3020201997) (lf 3020201997)) (node (lf 114912724033677) (lf 1035930175990972474) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177957) (lf 1071957875511640072) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812127763) (lf 9329000488) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 963886874261880872) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1745107) (lf 1117015861346893920) (lf 1745107) (lf 1745107)) (node (lf 8121147495) (lf 7305658332095684329492) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 963872583899070522) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956079) (lf 9150620983040286703660) (lf 69823350956079) (lf 69823350956079)) (node (lf 66526963769369) (lf 134702523695130) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178773) (lf 7674755346455666966554) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3473749) (lf 7969930296323065118788) (lf 1597579)) (node (lf 56628003282983) (lf 1117009263874179096) (lf 56628003282983) (lf 56628003282983)) (node (lf 15503777987) (lf 16107044970) (lf 15503777987) (lf 15503777987)) (node (lf 1876069) (lf 5682263782215928414216) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 1026906485403975708) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214727) (lf 1026926276613275712) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 7453151215494289850380) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 83418980732527781374738436) (lf 12886007872) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 136347898544168) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510599237781) (lf 1103473177297993736) (lf 121510599237781) (lf 121510599237781)) (node (lf 206716307161176) (lf 7969885233938512265236) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 4228112411) (lf 112158642372619) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372703) (lf 12214681654) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967087259) (lf 134702523793446) (lf 14967087259) (lf 14967087259)) (node (lf 3293467) (lf 855785095276511268) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 774704900767809564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027366537) (lf 8486367065097252634678) (lf 14027366537) (lf 14027366537)) (node (lf 15504007367) (lf 6493947543058389352456) (lf 15504007367) (lf 15504007367))) (node (node (lf 1302673) (lf 112159246352408) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 13690830888) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092566125297862) (lf 8486511196778003169364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 202317723467824) (lf 828753600296828940) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 84023517438318590189256710) (lf 15301640203) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12886417590) (lf 8486322023603420708908) (lf 12886417590) (lf 12886417590)) (node (lf 103367511432038939215151126) (lf 1103478675124649996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 7231871356900223533078) (lf 3162371) (lf 3162371))) (node (node (lf 15100797085) (lf 131950456062064) (lf 15100797085) (lf 15100797085)) (node (lf 1597507) (lf 116561118134336) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 1103512761998884906) (lf 15101305045) (lf 15101305045)) (node (lf 3522857) (lf 882806693175001126) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1237127) (lf 3359083) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 9150359765465805717532) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 8855473083357955145782) (lf 1679437) (lf 1679437)) (node (lf 1892581) (lf 7674593206973476683784) (lf 1892581) (lf 1892581))) (node (node (lf 5435957261) (lf 327687) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446953) (lf 100064014286888) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101206733) (lf 8855464093750886432854) (lf 15101206733) (lf 15101206733)) (node (lf 2023669) (lf 7010438369321756573716) (lf 2023669) (lf 2023669))) (node (node (lf 1261056275853262868) (lf 1032203) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 104466155454634) (lf 918828890439909420) (lf 104466155454634) (lf 104466155454634)) (node (lf 9076798002144061571270) (lf 1103500665894404116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227913) (lf 1071957876451164182) (lf 3227913) (lf 3227913))) (node (node (lf 2886000675) (lf 954857684640038936) (lf 2886000675) (lf 2886000675)) (node (lf 55530505150531) (lf 136353133035596) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101321431) (lf 134705074077790) (lf 15101321431) (lf 15101321431)) (node (lf 3211583) (lf 891813893100847152) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548899) (lf 3342667) (lf 972886383511928902) (lf 548899)) (node (lf 10773348923200854310916) (lf 1032216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 131956428636256) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 1103500669920936016) (lf 1859683) (lf 1859683))) (node (node (lf 1663115) (lf 3252619) (lf 1663115) (lf 1663115)) (node (lf 130304007577771) (lf 7822257242551085383708) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 102263037968442) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 8191327221019652587528) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 11543830572) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1117009263874179112) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1117018059967381604) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 7969759133148945661972) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537361557) (lf 1080966172666970123) (lf 10537361557) (lf 10537361557)) (node (lf 69823216705591) (lf 94566456573996) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709622509781) (lf 1103478676735262756) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211543) (lf 7010510435711887654948) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 8191327255104513048646) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 117654858416152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489704943750) (lf 16107159664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 195719848296484) (lf 828743704423596040) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 7527046286980976582794) (lf 3506559) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 1116978477951549468) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1116998269160849472) (lf 7449731143) (lf 7449731143)) (node (lf 110621361574202983892762670) (lf 8781316788803793485836) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 85771907383428) (lf 13691347020) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107859607) (lf 112161729380396) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 1103486371437723656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130745) (lf 8191327227616722354196) (lf 16712130745) (lf 16712130745))) (node (node (lf 6375858207) (lf 1026938371845161046) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299327662) (lf 105565599039546) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14967005339) (lf 1103492970520854566) (lf 14967005339) (lf 14967005339)) (node (lf 3195173) (lf 999900283352629284) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 954848888546983964) (lf 26940786647049) (lf 26940786647049)) (node (lf 1777873) (lf 8486457137089800208438) (lf 1777873) (lf 1777873)) (node (lf 16040911015) (lf 828752500516749320) (lf 16040911015) (lf 16040911015))) (node (node (lf 1433739) (lf 125353386082328) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 15301640232) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192781) (lf 1035944469642133588) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194289) (lf 7969786150348663422988) (lf 16175194289) (lf 16175194289))) (node (node (lf 100615985488019) (lf 1106026) (lf 100615985488019) (lf 100615985488019)) (node (lf 136352328261814) (lf 819749698637578284) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804653084887) (lf 1103492968776024076) (lf 135804653084887) (lf 135804653084887)) (node (lf 3252619) (lf 8191102048734865047574) (lf 3252619) (lf 3252619))) (node (node (lf 15101075613) (lf 10469212184) (lf 15101075613) (lf 15101075613)) (node (lf 6644359235) (lf 126456722931776) (lf 6644359235) (lf 6644359235)) (node (lf 14832803997) (lf 1103490772168654896) (lf 14832803997) (lf 14832803997)) (node (lf 3260715) (lf 972878685722574886) (lf 3260715) (lf 3260715)))) (node (node (node (lf 22541666164741) (lf 3506539) (lf 22541666164741) (lf 22541666164741)) (node (lf 837764100167843978) (lf 112160655638556) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388872717) (lf 1080963974583681078) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712081637) (lf 6494019600652427411464) (lf 16712081637) (lf 16712081637))) (node (node (lf 9731940489) (lf 100064618266664) (lf 9731940489) (lf 9731940489)) (node (lf 91882494582086001678942224) (lf 1008908577555300392) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709085556881) (lf 1117010363385987158) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023651) (lf 8781325800401094754324) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 954863185621057590) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 9150539918246993887276) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798002144061472918) (lf 1103473178237517846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178765) (lf 7969903249436533407766) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 1035922479140667416) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021381) (lf 125358553464916) (lf 55531042021381) (lf 55531042021381)) (node (lf 14967038159) (lf 1103492972131467326) (lf 14967038159) (lf 14967038159)) (node (lf 3350935) (lf 999900284157935664) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 8781623053369664536624) (lf 90117)) (node (lf 12013854883) (lf 12482723864) (lf 12013854883) (lf 12013854883)) (node (lf 14295802051) (lf 14228111444) (lf 14295802051) (lf 14295802051)) (node (lf 1585320401457315920) (lf 1103496271069052996) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9740061028098481635332) (lf 3309935) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941055131661) (lf 126454307012636) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301387) (lf 9150449853951027707962) (lf 121510062301387) (lf 121510062301387)) (node (lf 61030076604459) (lf 7969786148149640167432) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456905) (lf 116557292929064) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607919) (lf 963875879145439272) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353681) (lf 9150612004428334268512) (lf 132506252353681) (lf 132506252353681)) (node (lf 1728691) (lf 6493992585651732906004) (lf 1728691) (lf 1728691))) (node (node (lf 102814874558611) (lf 1035927978913873974) (lf 102814874558611) (lf 102814874558611)) (node (lf 532509) (lf 9150548925446248644652) (lf 532509) (lf 532509)) (node (lf 48934106603545) (lf 1103490770423824406) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326221) (lf 6272631660065350516762) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335429) (lf 3178833) (lf 999910180299456586) (lf 1335429)) (node (lf 1026915284114751620) (lf 1116998268757737496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687883331) (lf 131956697071716) (lf 56630687883331) (lf 56630687883331)) (node (lf 6913024035) (lf 1103512765488545886) (lf 6913024035) (lf 6913024035))) (node (node (lf 81000834017446539126980612) (lf 3473785) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 8486421093999130017820) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 8265105220901695832128) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574827) (lf 6124985642184786214924) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161240211) (lf 1116987274916986924) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 117656200593448) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 1117019159881777254) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 936849887495585812) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312397) (lf 105560230330379) (lf 10537312397) (lf 10537312397)) (node (lf 96111964126363120197550110) (lf 105565330604086) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16711885015) (lf 1103492970386636836) (lf 16711885015) (lf 16711885015)) (node (lf 3424537) (lf 7969759141945038684196) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3162463) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360931) (lf 1080987063388209176) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564335815) (lf 8855274924974350483510) (lf 14564335815) (lf 14564335815)) (node (lf 9003074083391570215076) (lf 6493929528659879837704) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385031) (lf 9060024344) (lf 385031) (lf 385031)) (node (lf 4228243495) (lf 1026915279751708712) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 8265105231896812109908) (lf 16040730831) (lf 16040730831)) (node (lf 1080995317645164718) (lf 828744804203675660) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 116558702747780) (lf 14362001419) (lf 116558702747780) (lf 116558702747780)) (node (lf 7010591510958326464662) (lf 126455380754476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775720983) (lf 1103500665089097736) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941725) (lf 6493992586751244533782) (lf 1941725) (lf 1941725))) (node (node (lf 10671579287) (lf 123152416636939) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 125356808634426) (lf 1581121) (lf 1581121)) (node (lf 122060556288154) (lf 1103478677137915946) (lf 122060556288154) (lf 122060556288154)) (node (lf 3227943) (lf 8781623046772594769956) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7231862348606289805445) (lf 3506533) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831877675) (lf 94568469331996) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 8412724203990356328502) (lf 1663051) (lf 1663051)) (node (lf 127008828350631) (lf 7969732104954111623176) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433759) (lf 9060728856) (lf 1433759) (lf 1433759)) (node (lf 35737416622121) (lf 1032232) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396716473473078771728) (lf 116556689129556) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16174948529) (lf 972878683977744396) (lf 16174948529) (lf 16174948529))) (node (node (lf 963870385950048390) (lf 16107044875) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3959775259) (lf 837764095804915756) (lf 3959775259) (lf 3959775259)) (node (lf 122609976631495) (lf 1103473178103300116) (lf 122609976631495) (lf 122609976631495)) (node (lf 3449251) (lf 7969786155846221561878) (lf 3449251) (lf 3449251))) (node (node (lf 1008911880251736208) (lf 327704) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13624729795) (lf 116561923440716) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701903) (lf 1103512762401538096) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211569) (lf 8781587019075087368230) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 999903583229689918) (lf 155655)) (node (lf 8338730055520019054755) (lf 14362001432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295867589) (lf 14362165334) (lf 14295867589) (lf 14295867589)) (node (lf 15101321437) (lf 1103496271203270726) (lf 15101321437) (lf 15101321437))) (node (node (lf 106507) (lf 3441009) (lf 106507) (lf 106507)) (node (lf 3288703013) (lf 10470015004) (lf 3288703013) (lf 3288703013)) (node (lf 112713566560397) (lf 1026922976736215098) (lf 112713566560397) (lf 112713566560397)) (node (lf 1630363545428901930) (lf 936849886690279432) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1204243) (lf 125353386082344) (lf 1204243) (lf 1204243)) (node (lf 132504104607889) (lf 1026932871938015272) (lf 132504104607889) (lf 132504104607889)) (node (lf 5704933443) (lf 1117015860944126048) (lf 5704933443) (lf 5704933443)) (node (lf 2007253) (lf 828753600833699860) (lf 2007253) (lf 2007253))) (node (node (lf 12550627475) (lf 100064618856502) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244511) (lf 1026915281496997932) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526963769429) (lf 1103503964563554326) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 936849887898239002) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3375445) (lf 999917876880851032) (lf 1335431)) (node (lf 1368103) (lf 1035944469373550616) (lf 1368103) (lf 1368103)) (node (lf 12027736550504854511622) (lf 131956831289446) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15504007363) (lf 6272523563778688778248) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293049477) (lf 3219847) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 8412724189696705167388) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465223) (lf 963875881829974080) (lf 5436465223) (lf 5436465223)) (node (lf 62129856897071) (lf 7010429357724455305228) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46731190542357) (lf 12482723851) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 1080990361923141672) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531270608053633044) (lf 1103464381204840456) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 7969849205141493235732) (lf 16577781943) (lf 16577781943))) (node (node (lf 990878240020267148) (lf 963882479503720524) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691405487) (lf 123157516910646) (lf 106115691405487) (lf 106115691405487)) (node (lf 16711950553) (lf 1103512761596231716) (lf 16711950553) (lf 16711950553)) (node (lf 3195163) (lf 7674638258362913259556) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 126452293746712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630345) (lf 7896071254737473241142) (lf 1630345) (lf 1630345)) (node (lf 13208400242012121219142) (lf 8191029983444245594120) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81605370723245044590002182) (lf 1138712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 12214255656) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 9150548947436481200212) (lf 14966972615) (lf 14966972615)) (node (lf 202317723713616) (lf 6493992581253686394892) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 47830836387863) (lf 15033171979) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 11543756844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 1103472078054785036) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884563640382) (lf 6494001593950499291158) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14966579351) (lf 1080990363466727526) (lf 14966579351) (lf 14966579351)) (node (lf 12953575601) (lf 136351925076026) (lf 12953575601) (lf 12953575601)) (node (lf 1810645) (lf 1103492970789290026) (lf 1810645) (lf 1810645)) (node (lf 3408169) (lf 7674638259462424887334) (lf 3408169) (lf 3408169)))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (node (lf 96218878664867) (lf 8264916049926136627228) (lf 96218878664867) (lf 96218878664867)) (node (lf 13893214411) (lf 1026920777712959542) (lf 13893214411) (lf 13893214411)) (node (lf 9076870067985174806694) (lf 828753600028393480) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 918820094950866972) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 963870381587218472) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101206735) (lf 8855446079352376918102) (lf 15101206735) (lf 15101206735)) (node (lf 811091) (lf 6272568606372032331796) (lf 811091) (lf 811091))) (node (node (lf 48929945346069) (lf 16643981323) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911276699) (lf 7896071249239915102252) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976533143) (lf 1103489670777962516) (lf 122609976533143) (lf 122609976533143)) (node (lf 3383707) (lf 936849887629803542) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 837764092583575576) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 126457528238156) (lf 15235375299) (lf 15235375299)) (node (lf 12913288357932668928030) (lf 134703731900490) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3359031) (lf 7969786166841337839658) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548875) (lf 3195211) (lf 972885284000301124) (lf 548875)) (node (lf 55528088969221) (lf 868376) (lf 55528088969221) (lf 55528088969221)) (node (lf 14295801989) (lf 125359358771296) (lf 14295801989) (lf 14295801989)) (node (lf 15101305041) (lf 1103496271471706186) (lf 15101305041) (lf 15101305041))) (node (node (lf 1155211) (lf 3359091) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 8264961085922410414108) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301325) (lf 8855473085556978401338) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177933) (lf 7969849198544423469064) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 131950455947304) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 1008922871206674472) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916739) (lf 1035953265735155812) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 7674593213570546450452) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946378253) (lf 1008908580172857402) (lf 1946378253) (lf 1946378253)) (node (lf 69823350956063) (lf 1035922480751755308) (lf 69823350956063) (lf 69823350956063)) (node (lf 12691792317210438565912) (lf 1103492969715548186) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3195157) (lf 6272640672762163413028) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3490133) (lf 8781560015069509140550) (lf 1335443)) (node (lf 56628540153895) (lf 116556688949272) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430101703) (lf 16643981418) (lf 14430101703) (lf 14430101703)) (node (lf 195719848542276) (lf 6051198663690790535176) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 6346382602072256233604) (lf 3408255) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 1035913684658733084) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 8855473088855513284672) (lf 6375989323) (lf 6375989323)) (node (lf 110620845065368920025317422) (lf 7674512144379207122956) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182981044251920580612) (lf 12885426187) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957911) (lf 100067101294636) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307415701) (lf 1103475376321282056) (lf 119311307415701) (lf 119311307415701)) (node (lf 25233924214) (lf 8191246162823429537812) (lf 25233924214) (lf 25233924214))) (node (node (lf 6375596059) (lf 963886877550231636) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309487) (lf 131953610063926) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832787659) (lf 1103486373450989606) (lf 14832787659) (lf 14832787659)) (node (lf 3326235) (lf 891813892295540772) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 10469310492) (lf 26940786663461) (lf 26940786663461)) (node (lf 1777861) (lf 8855301946572114755638) (lf 1777861) (lf 1777861)) (node (lf 15504007335) (lf 6125057697579801018376) (lf 15504007335) (lf 15504007335))) (node (node (lf 1433745) (lf 116557292929048) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 14227767336) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 8855446078252865290324) (lf 1712209) (lf 1712209)) (node (lf 16175194349) (lf 7969759128750899150860) (lf 16175194349) (lf 16175194349))) (node (node (lf 84023517546404981246148614) (lf 15301959780) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136352328261814) (lf 819749697295401004) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311441748167) (lf 134702523580428) (lf 119311441748167) (lf 119311441748167)) (node (lf 3187075) (lf 7305658333195195957270) (lf 3187075) (lf 3187075))) (node (node (lf 15101075615) (lf 131949851967499) (lf 15101075615) (lf 15101075615)) (node (lf 4765294659) (lf 117660629778496) (lf 4765294659) (lf 4765294659)) (node (lf 15101305037) (lf 134702523875376) (lf 15101305037) (lf 15101305037)) (node (lf 3162411) (lf 891813892429758502) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1368199) (lf 3391851) (lf 1368199) (lf 1368199)) (node (lf 6862972516324592599178) (lf 100066027552796) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 1035927978309894198) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081639) (lf 7969741112153366380552) (lf 16712081639) (lf 16712081639))) (node (node (lf 3288473609) (lf 1105960) (lf 3288473609) (lf 3288473609)) (node (lf 62125695639569) (lf 864793387331960872) (lf 62125695639569) (lf 62125695639569)) (node (lf 16174948557) (lf 9150611998930776129622) (lf 16174948557) (lf 16174948557)) (node (lf 2007267) (lf 7453160227091591118868) (lf 2007267) (lf 2007267))) (node (node (lf 1261056275853262856) (lf 1138814) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 104466155454618) (lf 7896161321232462676012) (lf 104466155454618) (lf 104466155454618)) (node (lf 8191327264458147414166) (lf 1103503964429336596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260681) (lf 7305766419586253045782) (lf 3260681) (lf 3260681))) (node (node (lf 3422871587) (lf 963864884028997656) (lf 3422871587) (lf 3422871587)) (node (lf 55531042021443) (lf 13691240524) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321423) (lf 134706147819630) (lf 15101321423) (lf 15101321423)) (node (lf 3244351) (lf 909828291610361904) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 999907981276201030) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1035930175722176536) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 136354475212896) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 1103503968455868496) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 8412553052910864777244) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 1080966173606936634) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 8781623031379431981064) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 11543085067) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 116556688949288) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 9150666049822886068324) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 828759098391920660) (lf 8523800631) (lf 8523800631))) (node (node (lf 10537361549) (lf 102263642112058) (lf 10537361549) (lf 10537361549)) (node (lf 69823216705583) (lf 9150666019036560490540) (lf 69823216705583) (lf 69823216705583)) (node (lf 14564384981) (lf 134702523777060) (lf 14564384981) (lf 14564384981)) (node (lf 3227927) (lf 7305658340891777351716) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1080981565829988376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027382981) (lf 16644030584) (lf 14027382981) (lf 14027382981)) (node (lf 15369789605) (lf 7010429355525432049672) (lf 15369789605) (lf 15369789605))) (node (node (lf 253969) (lf 9060024331) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 11543085096) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 8412679180088710447180) (lf 7449862223) (lf 7449862223)) (node (lf 131957436235982) (lf 6051207673089068548108) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 954848892909928580) (lf 14228185172) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 116559775957036) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 1103489669972656136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16711884985) (lf 8781623037976501747732) (lf 16711884985) (lf 16711884985))) (node (node (lf 1302683) (lf 1035945571099918422) (lf 1302683) (lf 1302683)) (node (lf 864796144299327646) (lf 112162668904506) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14966939803) (lf 1103496269055787046) (lf 14966939803) (lf 14966939803)) (node (lf 3227941) (lf 1071957877390688292) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3375461) (lf 13221601413) (lf 13221601413)) (node (lf 1333091880732508196) (lf 1008892084880736284) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14564335753) (lf 954863185017077814) (lf 14564335753) (lf 14564335753)) (node (lf 16577781959) (lf 7010501413119470108680) (lf 16577781959) (lf 16577781959))) (node (node (lf 1695883) (lf 126452897726488) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 15435874344) (lf 16040583343) (lf 16040583343)) (node (lf 62127843418129) (lf 8855473099850629562452) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507191877809) (lf 855785093665898508) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118209782145171) (lf 868363) (lf 118209782145171) (lf 118209782145171)) (node (lf 16644571321) (lf 7527109346167288709164) (lf 16644571321) (lf 16644571321)) (node (lf 122610110881943) (lf 1103496267310956556) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260675) (lf 8781397859094644441110) (lf 3260675) (lf 3260675))) (node (node (lf 15101075601) (lf 954848888546885656) (lf 15101075601) (lf 15101075601)) (node (lf 13356277955) (lf 12885770304) (lf 13356277955) (lf 13356277955)) (node (lf 14832738461) (lf 1103492971191943216) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 999900283486847014) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541666230281) (lf 3539307) (lf 22541666230281) (lf 22541666230281)) (node (lf 837765199679471754) (lf 116558702215196) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1495239061920104516) (lf 1116992771602710582) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1974501) (lf 7969759126551875895304) (lf 1974501) (lf 1974501))) (node (node (lf 1187981) (lf 100059182333963) (lf 1187981) (lf 1187981)) (node (lf 91882494649641645491191824) (lf 1035930175722176552) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132505178579089) (lf 117656200757334) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023635) (lf 6125012668180596998164) (lf 2023635) (lf 2023635))) (node (node (lf 10404098780955983101962) (lf 963870384875814966) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 532539) (lf 954857687458938924) (lf 532539) (lf 532539)) (node (lf 9076798001593970114710) (lf 1103478675795738646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 7969930271034297679894) (lf 3195149) (lf 3195149))) (node (node (lf 11476967587) (lf 1080958476085461016) (lf 11476967587) (lf 11476967587)) (node (lf 11953868503918561476612) (lf 126458065109076) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 14967038111) (lf 1103496270666399806) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 1071957878195994672) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 882809992917844030) (lf 155653)) (node (lf 15235080355) (lf 12885426200) (lf 15235080355) (lf 15235080355)) (node (lf 15369543875) (lf 123159664394326) (lf 15369543875) (lf 15369543875)) (node (lf 193520556818520) (lf 1103500669115629636) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 9740061028098951421958) (lf 3342703) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3020251173) (lf 10469851164) (lf 3020251173) (lf 3020251173)) (node (lf 130306155323595) (lf 8412679170193105797178) (lf 130306155323595) (lf 130306155323595)) (node (lf 58830516477995) (lf 855785093397463048) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1450129) (lf 116553870016523) (lf 1450129) (lf 1450129)) (node (lf 106114751766673) (lf 105560230330408) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609906966672) (lf 1026943868799320160) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1108019663920054450) (lf 7305649324896429572116) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10537361555) (lf 100062672109579) (lf 10537361555) (lf 10537361555)) (node (lf 368669) (lf 8412724198492798189612) (lf 368669) (lf 368669)) (node (lf 66526963769431) (lf 1103492969447112726) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 6493992588950267789338) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597573) (lf 3211601) (lf 1071967774337515594) (lf 1597573)) (node (lf 125355399856260) (lf 963886874261880856) (lf 125355399856260) (lf 125355399856260)) (node (lf 12027664488512300269574) (lf 136354743648356) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504023779) (lf 5460866824533992112136) (lf 15504023779) (lf 15504023779))) (node (node (lf 95117487743109) (lf 3506553) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 8265096193911231774748) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 8486466149786613104704) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856929871) (lf 6272559594774731063308) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7748434236364146507923) (lf 12214919222) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 1117015860944044072) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522516036) (lf 131949851967594) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130775) (lf 972878684514615316) (lf 16712130775) (lf 16712130775))) (node (node (lf 14832345237) (lf 1080969471201902603) (lf 14832345237) (lf 14832345237)) (node (lf 96114251527134608588390430) (lf 112162400469046) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101272277) (lf 1103496268921569316) (lf 15101272277) (lf 15101272277)) (node (lf 3490073) (lf 828759099465662500) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3211615) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298467) (lf 1117015860944044056) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712327) (lf 9150422830154240180278) (lf 1712327) (lf 1712327)) (node (lf 1892455) (lf 828744803935240200) (lf 1892455) (lf 1892455))) (node (node (lf 385055) (lf 196615) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 94565113888808) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 8412679184486756958292) (lf 13893198023) (lf 13893198023)) (node (lf 131407076245678) (lf 7969669056758351577100) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1237015) (lf 14362435670) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 11543593004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254343) (lf 1103503963624030216) (lf 65426915254343) (lf 65426915254343)) (node (lf 16376496348) (lf 828752501456273430) (lf 16376496348) (lf 16376496348))) (node (node (lf 12819095707) (lf 1080987063388209163) (lf 12819095707) (lf 12819095707)) (node (lf 4362592305) (lf 126456320278586) (lf 4362592305) (lf 4362592305)) (node (lf 120960373571738) (lf 134702523826218) (lf 120960373571738) (lf 120960373571738)) (node (lf 3260711) (lf 828755801064947750) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3539301) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 6715389547731715719196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175202411205714526218) (lf 8486511180285328752694) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 135805726941383) (lf 8191093033839028895752) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695903) (lf 10470088732) (lf 1695903) (lf 1695903)) (node (lf 62125695688745) (lf 837769590141796392) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027448525) (lf 9150666041026793046100) (lf 14027448525) (lf 14027448525)) (node (lf 1085498367919390896) (lf 7674737324360576057356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963870386419851398) (lf 16107266160) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 34638576115755) (lf 9150422824656682041388) (lf 34638576115755) (lf 34638576115755)) (node (lf 122609976631447) (lf 1103478675661520916) (lf 122609976631447) (lf 122609976631447)) (node (lf 3482023) (lf 855785094336987158) (lf 3482023) (lf 3482023))) (node (node (lf 123158188507280) (lf 102258474024984) (lf 123158188507280) (lf 123158188507280)) (node (lf 14161600707) (lf 117661435084876) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701855) (lf 134702926594110) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244337) (lf 8191327237512327004198) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286727) (lf 3293511) (lf 1071961177267748926) (lf 286727)) (node (lf 1351717) (lf 15033171992) (lf 1351717) (lf 1351717)) (node (lf 15369609413) (lf 131955757547606) (lf 15369609413) (lf 15369609413)) (node (lf 15101321433) (lf 1103500669249847366) (lf 15101321433) (lf 15101321433))) (node (node (lf 221195) (lf 3457393) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 6863008536317934354460) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 8855464078357723643962) (lf 121509793849485) (lf 121509793849485)) (node (lf 1630361895557480490) (lf 972878683709308936) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1543675923) (lf 126452897726504) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 112157300195368) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704933395) (lf 9150666047623862812768) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 7010510426915794632724) (lf 2023543) (lf 2023543))) (node (node (lf 6862900449933387776138) (lf 918836583665713163) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823350956091) (lf 1035922479409578028) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332287332377) (lf 1103512760656707606) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293455) (lf 972878684917268506) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3391829) (lf 1071975470918910040) (lf 1204363)) (node (lf 56627600613411) (lf 116555346771992) (lf 56627600613411) (lf 56627600613411)) (node (lf 98531217821735768159698950) (lf 136354877866086) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 6493884492663606050824) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479093893) (lf 3416479) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907596) (lf 1026906484061798428) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376005711) (lf 1026926275271098432) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574799) (lf 7231790286609372577804) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46730922074117) (lf 12483387450) (lf 46730922074117) (lf 46730922074117)) (node (lf 11437512784544503578662) (lf 131948912394280) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1531272257522401300) (lf 1103466580228128776) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577650871) (lf 7453367392674450538516) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302559) (lf 112157300195339) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 125356540198966) (lf 106115691405471) (lf 106115691405471)) (node (lf 1117015867454570708) (lf 1103475378334548006) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244315) (lf 7969786163542802956324) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630814725) (lf 3342687) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1117024657037197336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564335813) (lf 8265006136212335362102) (lf 14564335813) (lf 14564335813)) (node (lf 13208400242012121219110) (lf 6051225685288554807304) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187979) (lf 100064618266648) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 12482723880) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 963886876946251860) (lf 16040714439) (lf 16040714439)) (node (lf 202317723713584) (lf 828752500785184780) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 47832447000599) (lf 15033524320) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 6863008545114027376684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907527) (lf 1103473177566429196) (lf 65427317907527) (lf 65427317907527)) (node (lf 1720444884563509310) (lf 828753600967917590) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14966841503) (lf 126452897923174) (lf 14966841503) (lf 14966841503)) (node (lf 12953526449) (lf 12483280954) (lf 12953526449) (lf 12953526449)) (node (lf 1810637) (lf 1103500667370799146) (lf 1810637) (lf 1810637)) (node (lf 3424553) (lf 7969786164642314584102) (lf 3424553) (lf 3424553)))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 8412490002516081475612) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758980291) (lf 8855464076158700388406) (lf 13758980291) (lf 13758980291)) (node (lf 16175128805) (lf 7010510420318724866056) (lf 16175128805) (lf 16175128805))) (node (node (lf 1140957193) (lf 963856091224653852) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446957) (lf 1008906378532012072) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948559) (lf 9150593984532266614870) (lf 16174948559) (lf 16174948559)) (node (lf 811059) (lf 6493929535256949604372) (lf 811059) (lf 811059))) (node (node (lf 48929945346057) (lf 16644137080) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911211163) (lf 8265006130714777223212) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804653068439) (lf 1103490770289606676) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178761) (lf 972878684648833046) (lf 3178761) (lf 3178761))) (node (node (lf 2885984291) (lf 864785690750451736) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 13691076684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105785658228184424395685918) (lf 134704134553680) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3424567) (lf 972878685991010346) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3244363) (lf 1071964475802632260) (lf 286739)) (node (lf 10773096719422698307588) (lf 16107044888) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15369543813) (lf 126458870415456) (lf 15369543813) (lf 15369543813)) (node (lf 15101272273) (lf 1103500669518282826) (lf 15101272273) (lf 15101272273))) (node (node (lf 1269899) (lf 3391859) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 8412535038512355262492) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 1035930177333149754) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177901) (lf 7969885227341442498568) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 9060728872) (lf 10403094675) (lf 10403094675)) (node (lf 1080969475564880016) (lf 1035944469373550632) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14295916691) (lf 8855473108646722584676) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 7969741118750436147220) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946329101) (lf 1026922976333217799) (lf 1946329101) (lf 1946329101)) (node (lf 34638576148527) (lf 1080958476085968940) (lf 34638576148527) (lf 34638576148527)) (node (lf 12691900403601495457816) (lf 1103473179177041956) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3227925) (lf 6494001601647080685604) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3539285) (lf 7969930297422576746566) (lf 1597587)) (node (lf 56628540137507) (lf 1008923970718318616) (lf 56628540137507) (lf 56628540137507)) (node (lf 15503909063) (lf 1032298) (lf 15503909063) (lf 15503909063)) (node (lf 195719848542244) (lf 6124985639985762959368) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 7526974222789667537028) (lf 3441023) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 1116978477548781596) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 1035933475868033088) (lf 7449731147) (lf 7449731147)) (node (lf 110621361578709332567638062) (lf 7969660049559096819724) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 117108525670547) (lf 13690830855) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 102266124582956) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406084) (lf 1103478674856214536) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 206716307161176) (lf 7674755343157132083220) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 4228112407) (lf 1035944471588290644) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309471) (lf 136351656640566) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832722075) (lf 1103489671985922086) (lf 14832722075) (lf 14832722075)) (node (lf 3391773) (lf 936849888569327652) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 837755296490520604) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564237449) (lf 9150449851752004452406) (lf 14564237449) (lf 14564237449)) (node (lf 16577847527) (lf 6272631650169745866760) (lf 16577847527) (lf 16577847527))) (node (node (lf 1695889) (lf 117656804573208) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 14362001448) (lf 16040452267) (lf 16040452267)) (node (lf 62127843434573) (lf 9150593983432754987092) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107185) (lf 828759097855049740) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84023517546408279848181766) (lf 15436144742) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136352328261814) (lf 8855256905078282829868) (lf 136352328261814) (lf 136352328261814)) (node (lf 119311441748119) (lf 1103489670241091596) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 7674593214670058078230) (lf 3195139) (lf 3195139))) (node (node (lf 12953297041) (lf 136348502573176) (lf 12953297041) (lf 12953297041)) (node (lf 5033730115) (lf 123158187999296) (lf 5033730115) (lf 5033730115)) (node (lf 15101304989) (lf 1103486374122078256) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 909828290939273254) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1630343) (lf 3441003) (lf 1630343) (lf 1630343)) (node (lf 783720904639398026) (lf 102265050841116) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921869) (lf 100064014712886) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974503) (lf 8191102041038283653128) (lf 1974503) (lf 1974503))) (node (node (lf 5435957257) (lf 327691) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446929) (lf 918836583665713192) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027432081) (lf 1026938371241181270) (lf 14027432081) (lf 14027432081)) (node (lf 2007251) (lf 7969669061156398088212) (lf 2007251) (lf 2007251))) (node (node (lf 1261056275853246472) (lf 864791193073483830) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 104466155389082) (lf 8265096202707324796972) (lf 104466155389082) (lf 104466155389082)) (node (lf 9076798002144061571222) (lf 1103512760522489876) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293449) (lf 7969849206241004863510) (lf 3293449) (lf 3293449))) (node (node (lf 6644097059) (lf 1008900880973791256) (lf 6644097059) (lf 6644097059)) (node (lf 55531042086981) (lf 117661971955796) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321375) (lf 1103489673596534846) (lf 15101321375) (lf 15101321375)) (node (lf 3277119) (lf 936849889374634032) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1071965575314260038) (lf 1106053)) (node (lf 125905692565637) (lf 954868679756480536) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 15033417824) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 1103512764549021776) (lf 7181475939) (lf 7181475939))) (node (node (lf 42334217805837) (lf 3408249) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 8486340029205837201436) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 1116994970625966138) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080994217999302828) (lf 5534689831825006821388) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12013723795) (lf 11543863340) (lf 12013723795) (lf 12013723795)) (node (lf 3959840787) (lf 1008923970718318632) (lf 3959840787) (lf 3959840787)) (node (lf 1728707) (lf 1080989263351119972) (lf 1728707) (lf 1728707)) (node (lf 7986798679) (lf 7969786154746709934100) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832345243) (lf 918839882200645643) (lf 14832345243) (lf 14832345243)) (node (lf 69823216705567) (lf 1080958477025542188) (lf 69823216705567) (lf 69823216705567)) (node (lf 136903762043093) (lf 1103486373316771876) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277079) (lf 7674593222366639472676) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 1117010363385823256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564253893) (lf 7896044233139708969014) (lf 14564253893) (lf 14564253893)) (node (lf 15906676901) (lf 7969660047360073564168) (lf 15906676901) (lf 15906676901))) (node (node (lf 647185) (lf 1105931) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 837764092583575592) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 8486466156383682871372) (lf 14027448523) (lf 14027448523)) (node (lf 131957436235950) (lf 6124994649384040972300) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 116558702747794) (lf 14227767307) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015642841239) (lf 117659287601196) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834291348) (lf 1103490769484300296) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1121531563521802424) (lf 7969687076654419230742) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302679) (lf 1117010364392734806) (lf 1302679) (lf 1302679)) (node (lf 864796144299262110) (lf 116560715481146) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14161633435) (lf 1103500667102363686) (lf 14161633435) (lf 14161633435)) (node (lf 3309861) (lf 7969849213937586257956) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3391845) (lf 11074183301) (lf 11074183301)) (node (lf 1333088032240467976) (lf 85769020833820) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1712265) (lf 8265105215404137693238) (lf 1712265) (lf 1712265)) (node (lf 16577781927) (lf 7305649318299359805448) (lf 16577781927) (lf 16577781927))) (node (node (lf 1302663) (lf 9060565016) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 868392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192721) (lf 1035944470984310868) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177937) (lf 882806691430170636) (lf 16175177937) (lf 16175177937))) (node (node (lf 118209782210711) (lf 1138794) (lf 118209782210711) (lf 118209782210711)) (node (lf 1531963) (lf 7822257251347178405932) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 1103512759985618956) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293443) (lf 6494019608349008805910) (lf 3293443) (lf 3293443))) (node (node (lf 105563720745104) (lf 1008892084880637976) (lf 105563720745104) (lf 105563720745104)) (node (lf 13624713411) (lf 131954281152576) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 1103496269726875696) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 1071957877524906022) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79790579942186610048679940) (lf 3162479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 117658213859356) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104460) (lf 7896071256936496496698) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2040037) (lf 828759097586614280) (lf 2040037) (lf 2040037))) (node (node (lf 11879456909) (lf 105557411561479) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645491159056) (lf 102261695397928) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16175079633) (lf 9150666042126304673878) (lf 16175079633) (lf 16175079633)) (node (lf 2023603) (lf 6493947549655459119124) (lf 2023603) (lf 2023603))) (node (node (lf 10404224882845061103626) (lf 1008906381149601846) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 483373) (lf 8265105209906579554348) (lf 483373) (lf 483373)) (node (lf 1777753) (lf 134702523662358) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 8191327228716233981974) (lf 3244301) (lf 3244301))) (node (node (lf 12013838499) (lf 1116987273641295896) (lf 12013838499) (lf 12013838499)) (node (lf 11953940561512599404548) (lf 14227947604) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1008928926440472734) (lf 1103500668712976446) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178821) (lf 8191246178216592326704) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 891817192172601406) (lf 286725)) (node (lf 12013887651) (lf 13690830872) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 125358687682646) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457315920) (lf 1103503967650562116) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 79174032212100) (lf 3375473) (lf 79174032212100) (lf 79174032212100)) (node (lf 24741897609229) (lf 131951865233436) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 963872583295090746) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630363545429098570) (lf 882806691161735176) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1712273) (lf 117656804573224) (lf 1712273) (lf 1712273)) (node (lf 132504104607917) (lf 105561572507688) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 8855473106447699329120) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 7969732111551181389844) (lf 2040053) (lf 2040053))) (node (node (lf 12550643867) (lf 1080963975187660854) (lf 12550643867) (lf 12550643867)) (node (lf 1564735) (lf 9150593961442522431532) (lf 1564735) (lf 1564735)) (node (lf 53332287348761) (lf 1103496267982045206) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 828753601236353050) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138823) (lf 3244369) (lf 972891881070067792) (lf 1138823)) (node (lf 1026915284114751620) (lf 1008922871206674456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736546106338197510) (lf 15301853284) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789635) (lf 6051162634893771505672) (lf 15369789635) (lf 15369789635))) (node (node (lf 112710479126669) (lf 3539321) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 8412679153700431380508) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 8855401031261475225664) (lf 1695823) (lf 1695823)) (node (lf 62129856929839) (lf 6493920523659648335884) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1220629) (lf 12214951990) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 125352782102568) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522515988) (lf 1103458883646619656) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130743) (lf 999900282278887444) (lf 16712130743) (lf 16712130743))) (node (node (lf 14832345229) (lf 105561572507659) (lf 14832345229) (lf 14832345229)) (node (lf 96114251522628260181950494) (lf 116560447045686) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 136904298930389) (lf 1103500666968145956) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522841) (lf 7010555471708161441828) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483134469) (lf 3244383) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 123153758814232) (lf 127005875364007) (lf 127005875364007)) (node (lf 1777863) (lf 7527136373262611120182) (lf 1777863) (lf 1777863)) (node (lf 56631493189671) (lf 7010438362724686807048) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647199) (lf 1105944) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 1116987273641295912) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 963886875604074580) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 6051225687487578062860) (lf 1974385) (lf 1974385))) (node (node (lf 47830433718291) (lf 15033171975) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653869361651925142) (lf 131952938975276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 1103512759717183496) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826438225983) (lf 7969732112650693017622) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966579355) (lf 123153758814219) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 12483117114) (lf 106115691389105) (lf 106115691389105)) (node (lf 122059885199514) (lf 1103489672254357546) (lf 122059885199514) (lf 122059885199514)) (node (lf 3309863) (lf 828759099599880230) (lf 3309863) (lf 3309863)))) (node (node (node (lf 73735) (lf 3359079) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 7527046286976412385308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 9150593966940080570422) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143297191) (lf 8781388844198808289288) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695919) (lf 10469212171) (lf 1695919) (lf 1695919)) (node (lf 62126769446959) (lf 864791188308672552) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085573325) (lf 1080980467258097748) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 6051207677487115059220) (lf 974947) (lf 974947))) (node (node (lf 7896026205551422750854) (lf 16643981319) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638576050203) (lf 837764097147093036) (lf 34638576050203) (lf 34638576050203)) (node (lf 118211661586583) (lf 134702523645972) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 882806692101259286) (lf 3514795) (lf 3514795))) (node (node (lf 123158188490896) (lf 11543085080) (lf 123158188490896) (lf 123158188490896)) (node (lf 15235342531) (lf 123158993305676) (lf 15235342531) (lf 15235342531)) (node (lf 12913288357932668993614) (lf 134703329247300) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3309873) (lf 8781623047872106397734) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 909834889216999492) (lf 155659)) (node (lf 55528088969251) (lf 15301640216) (lf 55528088969251) (lf 55528088969251)) (node (lf 13758931077) (lf 136353804124246) (lf 13758931077) (lf 13758931077)) (node (lf 15101321425) (lf 1103503967784779846) (lf 15101321425) (lf 15101321425))) (node (node (lf 352267) (lf 3482023) (lf 352267) (lf 352267)) (node (lf 3288702989) (lf 7822239228152575868956) (lf 3288702989) (lf 3288702989)) (node (lf 130305886871693) (lf 1026922978078392378) (lf 130305886871693) (lf 130305886871693)) (node (lf 13355938164155175485482) (lf 999900281473581064) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1812111379) (lf 126453166161960) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564880044) (lf 112158642372648) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430150867) (lf 1080987064327864416) (lf 14430150867) (lf 14430150867)) (node (lf 8523817079) (lf 7231871355800711905300) (lf 8523817079) (lf 8523817079))) (node (node (lf 1286173) (lf 918836587893719098) (lf 1286173) (lf 1286173)) (node (lf 69823350956087) (lf 8855473077860397006892) (lf 69823350956087) (lf 69823350956087)) (node (lf 66526426865689) (lf 1103472078994309146) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326223) (lf 7674701303260138422298) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3424597) (lf 1071978769453793374) (lf 1335435)) (node (lf 30239724216359) (lf 1080980466318344216) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430036163) (lf 15436071014) (lf 14430036163) (lf 14430036163)) (node (lf 1035953273856082082) (lf 7674476113383164837896) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 112711552835717) (lf 3359103) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 8855464061865049227292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747535) (lf 8855464081656258527296) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574767) (lf 7305577262904345001996) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10182728842672787832836) (lf 12885426183) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11437512784544503578646) (lf 131949851967528) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 117112149942421) (lf 1103472077786349576) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 7674728321559367811092) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 1117004866834595916) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372719) (lf 126456051843126) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967087307) (lf 1103478676869480486) (lf 14967087307) (lf 14967087307)) (node (lf 3277083) (lf 8781442902787499622436) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 136347898544152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712325) (lf 8412580088802280210486) (lf 1712325) (lf 1712325)) (node (lf 16040911075) (lf 6125012661583527231496) (lf 16040911075) (lf 16040911075))) (node (node (lf 1187975) (lf 102263641554968) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 12885426216) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 8412724220483030745172) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792661942320) (lf 7969732107153134878732) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84022336846697872777953286) (lf 15301927012) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136902151184567) (lf 7822239236948668891180) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232641372183) (lf 1103475376589717516) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884026638398) (lf 7010510428015306260502) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12953313437) (lf 131948912394251) (lf 12953313437) (lf 12953313437)) (node (lf 106115624272048) (lf 112163071557696) (lf 106115624272048) (lf 106115624272048)) (node (lf 1810589) (lf 1103503965905731626) (lf 1810589) (lf 1810589)) (node (lf 3457321) (lf 855785095410728998) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122439) (lf 3539303) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 8486276978811053899804) (lf 102815948431523) (lf 102815948431523)) (node (lf 927853687049044106) (lf 1026920779055136822) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16711999717) (lf 7305658325498614562824) (lf 16711999717) (lf 16711999717))) (node (node (lf 3288473613) (lf 1026906483658555399) (lf 3288473613) (lf 3288473613)) (node (lf 35737416572945) (lf 1116992771199516712) (lf 35737416572945) (lf 35737416572945)) (node (lf 132506252353743) (lf 1026938369899003990) (lf 132506252353743) (lf 132506252353743)) (node (lf 1666396739890462770) (lf 828744804740546580) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 48929945329673) (lf 1106046) (lf 48929945329673) (lf 48929945329673)) (node (lf 102816351084699) (lf 8486367059599694495788) (lf 102816351084699) (lf 102816351084699)) (node (lf 135804116066455) (lf 1103496267847827476) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211529) (lf 999900282413105174) (lf 3211529) (lf 3211529))) (node (node (lf 3422855203) (lf 918828887084204056) (lf 3422855203) (lf 3422855203)) (node (lf 1613893) (lf 131955086458956) (lf 1613893) (lf 1613893)) (node (lf 12913288357382309134366) (lf 134704671424600) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3522871) (lf 855785096081817648) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3260747) (lf 936857586492899398) (lf 548883)) (node (lf 88255274378863047984037892) (lf 16643981336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 15033253984) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714764496) (lf 1103512764146368586) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1400971) (lf 3506547) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 8486322014807327686684) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 1080966172667363386) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 8191246156226359771144) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 11543085063) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475564863632) (lf 116555346772008) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1761491) (lf 1080989262411546724) (lf 1761491) (lf 1761491)) (node (lf 8523800679) (lf 8781397857995132813332) (lf 8523800679) (lf 8523800679))) (node (node (lf 1279038238836817932) (lf 1035930177937129530) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576148511) (lf 1116987273641803820) (lf 34638576148511) (lf 34638576148511)) (node (lf 12691900407449987498008) (lf 1103475378200330276) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3162391) (lf 828753601907441700) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3359063) (lf 8191291226307494019142) (lf 1597603)) (node (lf 56628540203047) (lf 1026938369496236056) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 136355548954736) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603336999258325028) (lf 6493920521460625080328) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 9150666010240467468316) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 9150666030031676768320) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332299202606) (lf 8191020978444014092300) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117108525670533) (lf 13690830859) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091735) (lf 105564659515436) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406036) (lf 134702523547656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 25233924184) (lf 7969903248337021779988) (lf 25233924184) (lf 25233924184))) (node (node (lf 6375596055) (lf 116557293273172) (lf 6375596055) (lf 6375596055)) (node (lf 7084410014100092207262) (lf 12214845494) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967005387) (lf 1103490771497566246) (lf 14967005387) (lf 14967005387)) (node (lf 3440925) (lf 972878685588357156) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 918820090991149084) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613961) (lf 918834387998048310) (lf 1613961) (lf 1613961)) (node (lf 16040911047) (lf 6493992579054663139336) (lf 16040911047) (lf 16040911047))) (node (node (lf 1302667) (lf 123154362794008) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 15033172008) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192783) (lf 1008922873220038740) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194321) (lf 7674638245168773726220) (lf 16175194321) (lf 16175194321))) (node (node (lf 84023517546408279781031942) (lf 15435874315) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644513974) (lf 9150404810258172526636) (lf 16644513974) (lf 16644513974)) (node (lf 122610110881991) (lf 1103490769752735756) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227907) (lf 7969741119849947774998) (lf 3227907) (lf 3227907))) (node (node (lf 15100780689) (lf 774704900767711256) (lf 15100780689) (lf 15100780689)) (node (lf 5033746499) (lf 125357211287616) (lf 5033746499) (lf 5033746499)) (node (lf 14832804045) (lf 1103489672657010736) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 936849888703545382) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3457387) (lf 1122313) (lf 1122313)) (node (lf 837765199746654346) (lf 105563585773596) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 42336231399437) (lf 9150666024534118629430) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040039) (lf 8781397851398063046664) (lf 2040039) (lf 2040039))) (node (node (lf 5436219409) (lf 1138728) (lf 5436219409) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 954865381221548072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132506252353741) (lf 1035945570495938646) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007219) (lf 8191029990041315360788) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 918834384642424843) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 8855392013067104190508) (lf 102816283967642) (lf 102816283967642)) (node (lf 9076770979996205891734) (lf 1103472078725873686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326217) (lf 8781505945485701529622) (lf 3326217) (lf 3326217))) (node (node (lf 3422904355) (lf 1026915279751708696) (lf 3422904355) (lf 3422904355)) (node (lf 55530505150469) (lf 123159530176596) (lf 55530505150469) (lf 55530505150469)) (node (lf 123710025162959) (lf 1103490773108179006) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309887) (lf 972878686393663536) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 936859785516154954) (lf 1138821)) (node (lf 94569074278532) (lf 963875879145439256) (lf 94569074278532) (lf 94569074278532)) (node (lf 8412670172895966150788) (lf 126459138850916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181492323) (lf 1103503968992739416) (lf 7181492323) (lf 7181492323))) (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 9150422815860589019164) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 7896161332227578953792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 5682263784414951669772) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 1080958477629521964) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 1080981565829988392) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 1117018060370149476) (lf 1728659) (lf 1728659)) (node (lf 7986798647) (lf 855785094202769428) (lf 7986798647) (lf 7986798647))) (node (node (lf 86322065875085) (lf 1008911876090232843) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216672815) (lf 1116987274044571692) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101272279) (lf 1103489671851704356) (lf 15101272279) (lf 15101272279)) (node (lf 3293463) (lf 7969741127546529169444) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409359877) (lf 3178841) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 117656200593432) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1630405) (lf 8412553067204515938358) (lf 1630405) (lf 1630405)) (node (lf 15369543845) (lf 6051207670890045292552) (lf 15369543845) (lf 15369543845))) (node (node (lf 253963) (lf 100064618266635) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 963864884028997672) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 1026932873683042380) (lf 14027448519) (lf 14027448519)) (node (lf 1080995317645164718) (lf 6272568601973985820684) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 116558232961156) (lf 14228217940) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642742935) (lf 123156845821996) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 1103492968507588616) (lf 1761367) (lf 1761367)) (node (lf 2007277) (lf 6125057705276382412822) (lf 2007277) (lf 2007277))) (node (node (lf 1564831) (lf 117656804900950) (lf 1564831) (lf 1564831)) (node (lf 864796144030826654) (lf 117660227125306) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122060556353738) (lf 1103503965637296166) (lf 122060556353738) (lf 122060556353738)) (node (lf 3162407) (lf 7969885242734605287460) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3424613) (lf 13221666949) (lf 13221666949)) (node (lf 1333091880732508168) (lf 1116978477548240924) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1777801) (lf 8412679167994082541622) (lf 1777801) (lf 1777801)) (node (lf 15503777959) (lf 7453223270889304653832) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433735) (lf 131950455947288) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 16107044904) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502292496) (lf 1080980466318524500) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175177905) (lf 909828289194442764) (lf 16175177905) (lf 16175177905))) (node (node (lf 819742003734659206) (lf 16107044871) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228341803) (lf 8412553061706957799468) (lf 4228341803) (lf 4228341803)) (node (lf 119311441649815) (lf 1103464382010146836) (lf 119311441649815) (lf 119311441649815)) (node (lf 3318163) (lf 7969759134248457289750) (lf 3318163) (lf 3318163))) (node (node (lf 123155906789520) (lf 1035913683047514136) (lf 123155906789520) (lf 123155906789520)) (node (lf 14161584323) (lf 136352327729216) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701911) (lf 1103500667773452336) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522861) (lf 8191246172719034187814) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9739988966106397196292) (lf 3244399) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 123155772080156) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495237412451287052) (lf 8412580091001303466042) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2040049) (lf 7010555456314998652936) (lf 2040049) (lf 2040049))) (node (node (lf 14026940557) (lf 112155286634503) (lf 14026940557) (lf 14026940557)) (node (lf 106114751783085) (lf 1080966172666970152) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206673) (lf 1026943867457142880) (lf 15101206673) (lf 15101206673)) (node (lf 1859795) (lf 7969687075554907602964) (lf 1859795) (lf 1859795))) (node (node (lf 102815008792731) (lf 1008906378532012043) (lf 102815008792731) (lf 102815008792731)) (node (lf 483357) (lf 8412679162496524402732) (lf 483357) (lf 483357)) (node (lf 53332287348821) (lf 1103486372377247766) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260685) (lf 8781623039076013375510) (lf 3260685) (lf 3260685))) (node (node (lf 15235063971) (lf 94566456066072) (lf 15235063971) (lf 15235063971)) (node (lf 11953940565910645915652) (lf 131955623329876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1843297) (lf 1103490773510832196) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 8781541988576371720240) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p42484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x204c3c351a987ae4612883d1070195436615e90d8a34f04248d151a5900e204e4558812a347025c16480e88f0b019c065878511521db4040800722f5442618480e8965f04140ef4b2d819644240a84b2b96562cb43588b2ea34301cc16580e8a2270b64889519f8d8e138a8cbc1b1011a465a8cec5ff09bd466e2ff84e2a3330cac3e35197822246561959126a32713d4074519181aa0c528c7c03d014541ee12b82fd20f643628c6c4a900ce0f5c213518b80ce109a8c4c0cb0f0a22a441184e0a30f19d4362407f80ce002403f478f8f1e032a8c2c68308d1460e1948248a3031dc4413475980ce1d628bfc785019545f6065878511521db4040517b845208ea8bcc73b06a9225645688950ddd45de0fd82b095cb0e3457251758dc60c52042c067010945ce0338255008201f28b8c7710fc943ee87d8084a2df019c03f51138cce1b12873c067008601fa1d2c1ad01a2038c3a386b7074a1b1c1e183148f8f019c889884b0f8e08e400a800721cd444e03387750f3e444a883d107047d45b63a383a48feb22043fa516b8dc60c428b4c27d0619459e88587aca1db006c06590ed0ea91f6e42587daa2cb0b3c362516380e2072c2ad8160a2af06c4046915690032264400516183f60ab28afc6d920c5457608990da901f1fe4407515b8db20c528acc1a320fd455e1d181790fee212c3d847bf8f7e032a8aac059053607ec10f51538f0e032a877c367019643bc0bc50f983f243e28a8c72f06ad453e03380ed013e01fc8a6c7710ef9452e088814e84cb0d9c13250d180e643428a4c2cd0779451e0478264a28b2f1c1bd8bdaa28722043ec51418cda089289fc06f00a2432a89ec73b06b544ee41487f90f051e063ed884b0f01448604980fd0542448289cca1317fa04ac5425137859609223e7c88f0f9d435606590d500fd434616590d0a11b423430251358cee30a2899c6052263423439a489f9142227a3c6c78d019520f641e8859117120b6456882ca25f1c642ef874ca25b07141e050d381f6434a457c8b1115e42fa3c9c79311561dba895c4c301d11d8607c876096cb0dfc5b250db80e2072486d47d391521f4a894c1f10c9209023e1c8990f851dc644c8770a24f01a4065910902ad4496083861503c91dee455877a8fc31f8417c5123a086216a890c0590165445e047806b03e2445c13387c1223f22ac3ea5107a20e1f0a880c06b222d1efe3c288a90ef11d86049804f01651d7e40780cb0ec21e3a3a9c7bf0f8e1d4c3af876d101a4402404c78901951d6606587850f121d4c3ac876d101244068808080a23b032c21387892237226440451198f8e212c406511783e208ea88ac3d70a9e10b2889c07d000a053a881d1030195444604f82f7221f1dec3f1c8ab0fc5021e0288086a21b026425e80e8a20b4414065510b91321e6a884c79b220f22643c451058f1641cc0a751038f1a0bec3f3c75f0fcd44060048426a1ff1ac45a150d38126068c869479791521e5a87ec07d21f7032c86ad0d50ed943e616b8073066a092287bc8810f5d439687287bea1eb06bc0a750f391521efa3d5c8ab0f5520164548804a1e3032c877c7ab21db22ac3c350eb81a20c32874c0f9010d1f16089815e8f3b1e7444087c4a1cf053c03e879721cb22a43b650e391561e4a870c75f0f8d437e34390dd916621ce4568872a1b70cdc0af42298f8e032c3af878c844308840118228a1b307c411c50d785ee1f8606587e121ab22a43c250d380ae02ca868c1f90491223645b86cd0ecb1d9444650cf8e1e42f43a550cd804a00dc10f50cb8202021a864c4d30935411e387904687771c3c39943b98776038c1dc476b915e1dac44d87328fdf1c2c20585d70a691da63b487eea18f0dfc53650c58e16167439e50c38406081438250c18a4e1d9e41987350ece229285ed0bd115d42fe387874ca17b1dac44d8734a177039c2fe50b98e4e1c1c1a7873ca16f1c3c39a50b59e7200e2859c6050a12214c4178526a1631c6c3a647eb91621faa857c82d115a2142856c5cd0e8942ae0a6832ea15313ec372482f914220ba3d2c7670f49429e082830c8ec71d8c3f6832ea14b20ac41bc8b1106d428e1b98375064a09d2850c30b060603a284fc6d30e89427601980350c5d426e3908587029a154284cc6f320a9425e1698272a12b0b4413a50938e921b2c45788b1110d4246398908f8c06423644f88a110a5422e2848524a11307f40fd8376a10f0dcc1bb809703f60b4c13a50858ad6158c092508380de040c0435081822e04e283fc113027141f609c8033044941ee3df88a90fc141e606a80e503bd41de0048005000212ac2a3842502a241d6405907391021e72838c6510cb61c12837c0db01c200e279cc1fd03fe1c12799c4cf01d13bde79c8ef70a8e3cca836c101037a077a835c10120d301bc04348439152210a833c1130275079e2e984a483c3079c06881e0a0cb1a6c3a25063820a0f3418a506189be201445488228af30b3c36145738af21bec2b9505f8c261d1282ec1c103be182c3a2505b8e2a164439a50598d36415e37a90558bb61d12829c7330c6a414644e885d915a2172827c69b209b174c3a2504b89d613fc07450498e1e19ac34f90478e661d2c822c89b208722c445750418e26162439a503f8e2a1cd281ec5130a2a00e281dc20105a2094212dc23304b5) (q (ReplayFast.packedGroup 6 0x8ea942c09301f603a2941c021043d4a062e685c4912b2254326527f80b602d21d3c367074d49f602e8224a4f71dec4034ed781ea03b40798ed6a4f3109c93bd1ad010146d60e08107236949d6034854f112e41d40ab52738e120892938c0ef08ee0124051526f8086109c8d6916ea4db013c05a526b89861afa934c11b23bd499e2fc85170b7d49960e1811b0319498e34d84a2a4c318fc20f84530b9614da92fc5170b9217c42df525d822a06ec0cc818ca4b703c40248479014549660c681230b7d495e3b68080a4ab06f41e581e4a4a718443a246db80820202332c2cf0db5198633086650e091b6e36d8314a4a318bc382524f820a434c0d18057054a02d40a18f798bae3cde38587449de73bcc0b4816f1ef13bce779816d1e6d49362ec8744a49706fc0ee43e787ce0f943825249901e1092877c08f057e43ba923d0e5047546e615291b8a48b07ac8b99243a1ca08e28bac10922e949062658438a47f01c40e480e8a47b00f423c923ba2de48e68a680a0a46f1ddc91ac82909c548ce0e5815ea463072416683c7066e0eda8e3c071238d48be3708744a45b0b04404522b8d261d12914c367036205e2913c3bd077e489618f8376a4470eb40745221859a07348db4f33839a3cca90fc59b0a1e1fba90ec3d30849486e29f8160a43300642135217899e480a90ac341067a1c12799c2db1e6518ee31d8704a42711e405052118bae14da907c657087148363ce82408eb70544839875a8dbb1b743a241a981fe06a424980b4a41721643c7876d101e0204904c0090849481e3838744a40b153c0ab520385b61b0a900c523026147fe0c78138a3fb05448fdd16702f547e61ed8438a3ef00ac10f51f586ba0eda8f9c53f0c8a10e2153c2a70e8947c679c8226a3df1dc404051ed80a641a28f5c32906a147a61e98426a3cf0f241a851b9892a02da8d9c2db077d46a61ae83c3076d465e08381de87c3069c3a243df87c20f7c382518f80b20a9c24c80b6a31706cc42c518580a241a28c1c8570c0545fe15b825322f703bc023828d2221453e0b091298e5a0d121a5c03502c10d0e1a186fd0695446688c8426a22f1f643fa83a28f1301cc3c443a589760e92888c08b222144560459182a20f01ac8bd507d80d6441a83dc0f723651d7e258875e91630adc83d475380da1d4a132c08f04c922b607a84de915702448c248a9812246a2450c2c3232d22660369128912f12cc88a48938116453a447c05d20f9221603a91b8910712ac8c548818116463a43ec2bd222d0206033808080fb019c03e408380ce020a0bcc08d02f108e603582388147022c0514267811e099a0bdc08d02f505f6046817c885301b4214442780da109a04fc08b013d119e0488466884b01b4212442d80da10b2215c06d085508f6035823c848301ac120423b80d608ea11fc06b047d055e034815682a301a40a8415380d2054a0aac06902a9053e034814e88cb024423240a18116028223dc4d908f509a6047826888d30244234408780e2021a435c8a110d520ee450883a8fdb22843f647cd91421f323d1c8a10f45217e450885e903b22b440e47b5915a1ed23abc8990ead1eee44c87ba8f2b22643ca4859915245fa3a8c8a90ea12046454887c8ff722a440847df8ff61f7a3e8c7fb0fa11e9e3fd87a690af216442b483390b220ca410c859104121de447887690db223c436481f911e207a430c88f10c11d76458875c90e322c443848679162219a3fcc7f9110921363fc884c90531fe441448038ff2200a425c84b11051ef642587bc909322044244841910221023aac8ab0ea91ffe45587fe8f7322ac3dc46ef912e1bba3aec8930ddd006e3ae801a8eb71d6c00d47578eae006a3aac75500351d463a8801aa3cb0d9c0d882bf0745436603590d8a1eb044403490f4a26f01cc89b50c58e4a431284ac0972129425e04b9096a103017484040b7812602da124c073049111be04c846e84a301cc128424d80e60932125c0730495093e039824e84f7025c13d4273812e09ca13ac09704e909de04b827684f3025c13c45378e1614da0afc07102bd0596038816482cf01c40b340b5812602d2059c093016502e604980b882c701c40b1416180e20582321c7090c8514f6385853c8a731c2c29c45358e1614d229dc70b0a751cf6383873c831b02540c6503b80e640ea8f1c1bd0f8b01c43e251e18d2e1d128efc071037a057a874c69b0555432e03881bd21951f8e027807121d11f563f187d4a3bb1a6c24d514b836201ac195914a8f5f02343d751db838218340ef51d98c1a078221cc0750871475e29881428f5f05f43d78268a3ab17f48a1c5170b891ebe8a187ae8fef212c3fb48198ff220628e9c4f3093547463bc87a991521ea28e7c08b01de0a34023809ea39b19d418a51cb80e606f419c815ea39307e416c91b180e646c28e3c1bd01d1471601b841ea38707e411251c1886a15da889c4cd222546fe16a86c48f17132c33540cb8f16032a8dec04f00de43a28ddc05320d5420e0299082a373042425f80e8a36f04248dac4c101d1460e3df80a2a197432c0af515b80e20584865c02121951e6e167915a8f13019c06580670f1222643cd9183029d46ce36484e0a363196412551af878607928d6c8050ed91d7e03380910ebe46328d5c7ab100d41ee033907a912b225443447878196) (ReplayFast.packedGroup 6 0x503e09f8139281b176429a40c9884e032411d540b89be47be8f78826a81312a4239846507f6200440a54078cbe4e22a02c0e501aa0792a01c0d501a61b12a00c10f032205ea99dc2bb01de20223bfc36705061dfc0bc8005002a4cea3bfc7b121ee1f6c3bf8265000e027a99dc2b526754ffe0d7811102ad4ff603481b70f194fee28c93f987d61c129fbc02302714fd615e8240a7e7067c0a153f18b9a11ac93353ef8b3e185c9a4904aa7db05841a653eb941e2a040958bf8a7d32394095893aa7cf253c10888f29e0b3c1478385471dcd4f96039824b005e03a29f1c89d10ba18ca9f0c7110e614f7e28793dd8e5a1c129edc61d0c654f660df9330a7af1a1c86e8748a7ab208443153d38e5a15c29e8c6a3279f187496ad2d50d0d4f3630e885b10e21a1a9e5c6a10c3e1a1a9e4c69b01620ab220ac405082a00e29e3cfc51faa1a0c7ee53c58d423f729e1c85f1115491e9238080925b3d847e3832b1fdd247648e892ca78304ac85253bf842218e29dec5a327294eee04c80950b9e170a9dcc2bd10b14ede0178248a76b16849ca491d86fa24724a9c5d312a54ece821874a8ddf1bbc9d8c8330a494ebe049802d003e02549d6c13f03554eae2ed84a091ef23dc1ab49538d26254a9d1c093003e025c0178225055d4e5e0498097055a0aa434c939ea617169429a51c18126025c18393a29fd31d0c1564fa18e5247027ccc5d10b324ad2763c6b710961e3272dc399208d254e04c809309ee128249cc211124f187431a48f7a72e0364066801f005e1c1c8348249275e0f341e481d9124e24b447b8ec7043e247472d821112a6257413189391f27173c3a24939929a036c06680970d2e1a4449c850512ca13641758fe89cb7025c72d4ec7879a025c985801f005e4eac34c82249cb73b1c7c983671f32396c12b8fa69f273e847a0832b1f2524fe04c80950b964eb2474c8e9119604ac49f53af91d20dfc49650aba15605b41958f14a15738ec0b68f2a8e431c8485550a58a12160c2934f838e4205342c1812b0aa242942934ec78126025c04a8ec71f060a0c7c253ad8a2217129d5c093012e4ea61e682a8a74f193c38253a5a4e60aba9d1c69505594e86157939f803e00bc112539d8e2a4e723b1c76311694e761978735114f1da4453539b813202548a15399807a45bc8a68880a72f00b406b815ea72b1c9439e539385a20804125539185964e229c7c05b016d081e10382090e094e36382820906ed4e2e04782b50f194e260fc824aa70f17f4068850488d312c41eb842d234a11a29c2c60d0bf94e0e03581eb0ea14e0608283cd06194dfe324842aa6fb11bc2e692e4a6f702442598858a6f30b0c0dc8808a6ef09540f58214a6eb03cc07a8faaa6e705b40aa537181fa0a5c05b536f838a0db40c6536d8e2e1d2a9b5c10526d306fc07453678ba64d962448744a6c71b8c1e6830ea6c304149afc1c101d14d761648274a6b70b2414a935983f609ca457c8af11354d5e30e9052a6ab4144399534980e24d22957c517255d18de30e8636a6a74cc4074809506ed4d4623a84731d593bce7798358a51b4a34344534d8d9a3be63b288a29de71c940df934c9dd73bcc775816902de3dfc3418f5e9dd74d440b68eeb0d063be29a8cf190d063cea9a7ceb502da3a729a6c1e50b424d2e1a8873ca69301d42b95347820e03ec7595345895649dc21551eb879247aa9a1c03d268311d4050533b85064cea3eec7f90fb94cae087816926554cfe02e813ea67b1de404f533b813e1e048a3533981a6079299bc1af022205e299ac2cd06194cce8a6809ea403012c9005331812e0b4c07447938a461e4c8b7532f821a044474f47938f2604c224ac495016e1a54282532d8eaa1dba596c06916594cae0d7817922ce0542994c0610c7e0892993c06100714c9631593238e561c12990c3050d364c7e05482ac8fab0ad417b87d5228d4c7615a81ed04fe099a887d10f05f14c6e0e1811b02cd4c660e2836d05a60eda84bc36d212d4c5e3449315870e4c4e1308370a6230ef41b59226a61f0a9418bc0fd016d0c3e18b80d3061d4c360d28744a6170aac1569309834e0a9a983c3a9260b0c7c1b853038d521b32980d0430e914bfe26c9092a5fb08cc7e750b38afe42ca97dc61b0c694be6284857f0a4d4bde3548fdca5eb1934979c86710b54bc642e8634a5df15fc976c5df225e4bae30292e990ae22e2973c5d10a694b9628b85c0828704540c6413d8286008409e52e38d461d2a970c5110fdd4b7e16983bea5bb17cc23752db8a2214d296cc4cf0d854b5e07f8504a5ab18cc969c85f10e94b462e585110a6d4b3e416885d0c661bac29252cd8a1220b429252cb8a2214ea964c7090e894b1e0c381aaa58b1cb42bd52c38e5a0d1a958d2b10d154b0620892bf8a1e14e295ec5df0b0a181295dc4110a794ae62ee8748a56f20bc29252b58a1e14da345c6a30d154ace2e792aea56321c440d52af830e1702956c2d307794aae3ff8824a553227439a52a78b9a4a9638491e08c4f18a43138038a54714442df510986024422950c6f10e894a7e0eb81d101d14a7608281dca537169430b5299860e1b9294bc2d5252b07ec13a52938122022c94552918122023c944528f8e624a3644f8874a517136423e52898c3a1a32896c2d306da44b2943c06b101a446c87088090022))) (q (ReplayFast.packedGroup 6 0x8e2536c0f924d9299e5338a6d07ea29a2a51c2950c7e52860fd8222a93f14442e0549d8c5a00e2a42c70f2909526e1ea847308c942561009094a8d703b4999807c9f373e6c12b946aa933046c86d549794a6298c1088a80a92b04140ee81e5061a0c543f6c5d528751af601283dd281d1aee35d80e70d791bb6354874b116a1fb4435832d0dda193297ac61b25f61aa497a54938df21bcc37f90c329230b2c125548f80b602ca955c479009203c425583d325564874403911b0ffe209c1fd858d09bd4aae23c804901e2160c2c383fb2556137aa46c08d022206bc8764cd58b06161c2c48cd4a7c71c4430d93e30e65235e46b807500e215fc2c588d511c215cc2ee8234a8231924a08548b8bae14eaa44c6f50de215eaa43c19b0169521685e8748a85307aca1454838f8208e2a40d0e1047551fe10f8642a8fb451c3ed938aa8f70ca498c5479846a2382a3bc703069951d60db854f02a151ce0ec942ca8e306d47fe546f87060bdaa36c5cd094151ae12a8fa8a3ef00748fb540180965002915c5d3245551a637f853aa8cf3be43655465851a028aa31c8a30e6d3a5e24b8e96a8c307ac11c545f8d52192aa2ec07500e21bfc37c857aa8b71aa41c7936ca8b31c0c37e857aa8af1c4c39a544b9df20eeaa22c3cd22e950fe0f89106a2030af4880524584aa4912a1ec8af077550ee34a8744a853094ca0d53c581be033c18a527980520074385813e83eb061ca0b41f383ea07cc3ae526f9016446c8398809001e05428b9c6ff0df215da814c8130f813ff616191989d2f12643a24e8f892e1d12743c70f0e9126d634d80b1094926068468736921b0f5c232490b8b961d12483c8570c0922fe00c800724f108d6483873b046920e6021916f07fa1ffc3b744dd8c3618ca11ac4dd046a241c07080df00e6168c33f867d0cee237c46d883911ba1afc9e24839846a230c07080dd003a00ac12a85fd044a3ee226ec9070b46038406e806f1d1d08d648385a3046a137403889070e7601cc1a1894912820e1c49d92ef12dd13762d48906846b241c2d49029046a3a5c33e89070e76168c33f867708a650fc48189b51ffa137426b88391392242c45f8983046208b4038806f00ca3914743814b028e0fe41f990ec921701c4037814d1c8920e6038806f2856391211ace97205219f4483857d00ca03d48b98677287e240c2848ffd1302010ca2b88bb11f2242c486808121360fcc11a876d10721d44416812925f126d69378912920726d448149818a121494418882b10c220dc84d898311f2260412a92faa2e7168c4835029920e1cec814807300e200a400e8f4d02d204fc78550378eda2014212502980e601bc7354fc9a4f602824bec22512131a643a249078cfa231c4798f591212241c039801d005650ec112897d1f3e0f3412c8fcc92fb095412b83cd1f59242648380dd019e01bc74c943d03ca23cc85c807300de39cc0388e49003a00ac33e82251cc6094c74183c71d260cac4924237a2e61db411b8858920f25f448488c30b0e40a4392890692fb3f244be8725288925f685c944b12fa19dc81b8f9d287d3f267e48727118e25242c3858d1282270449d4fc99f9219dca2b526f930e08cc4e54fc98cfa19fc06780df062a007401582251f913cfe2a38f3e9f970f4c9374fc986a250a27cdcf9b04b23f227cec725138139c6039806f1ce23e7412c8fca92eb25d417889869393260411989c8a8af24941198954a8ab094c12a8e82a8a745c417c54519c6605ac71f544f84ae05bc7815029921240a42c389c1120d5136721816b1c6d512e014801d288a270409f88c7289301cc038806f289239040b78ee8a89301cc037816d02d638d2729c07300e201bc72954459282231c2c389489ca7394c0b68f3e938301d4038850f0aed25f633b8fdf205225f42c689b5936a08cc4bc497d92fa08cc4e05029921216344814e979d2e40a407080dd0bfa01c403a94418e4a50ce28b85769d2f5104814807500e601c400e802b0ae651147258e971efa3f947ac834f28560954a218fc09d2f3a5c7ac54318ffe0fea7acc0dd019e079274bc07300e23a5c7ac944528820d3c33b90379fbe161c7fec97d138208cc4844fdf918650c44664e97a0525114725944100ea01cc2a3816d1fbe3a5c1a788c3119a08cca194e9780ea51142a390372052392c0b688c300e601d47ef80df04ae45d47fe4e4b80ea01c40378e991c96151c74b5447920e25ec119867713755116038902900ea15cc4a054438cfa0892a20d029287a01c403a857300e640ac80d8f6f1fb6151c39e87230e4e50fe4dd897b0466241aa1ec0e101ba50f2a1dc0e101ba01c4a1d943f02da50f47b7543f81c20374815943da72a17f2a1dc0e101ba01bc9ca8e8f8bfa3a3aa1cc2410f3a055a814c0e101ba168c2fe9028a86f3a3c7b781691e4d40a639d8459205150d680d8649205d50ce33b88daa6034c0442748b9a30622e2a18c23311b550be14a830ca85b4fa446353e7a7ce2462a15c8c3120e053447c542980e601bc7358fc704b23e5aa13c25704aa3e92a12c07500de3a24a11c2571fe1508600e941f80560892856c69b215950768348023049101fe3b9880b00fe1092a0dc2b7220d1d4e3a9823aa83309eca0bc31f06e550560e1855f02c1500607881b30322484c8e89400a82707aca08c2c50475) (q (ReplayFast.packedGroup 6 0x55d6130809908c608340fd9563043a55bcabb837b17ba55d45eb557797922f0cabac68b0c3a550aab6c37b178509ae82c956b04d5551e01580df04f509ae23595150b9a481ca9a80b108da098404c846320ae1d1484c85c10de21c24aa38185030255b413582c92ac60ac40309533136955b613d80e903f60c141585059aada4162ab9cbbd06f62f4282cc5cd20b155c607181e4aadb0264236846b2ad602c40c281812ada09ecab182c90562018427989b4aadf2f841bd8bcca5a74b4c346556d805607ec88482b0aad71734ab4c18720b341642e055678d423372457c8af0e691a3e30f86b10d1d55763519484a307460caae55659066229485b556384f6037c01c556189e216ac30b555fa0865472aaec5cd2ab71704aacc6f50e89555e35190ceaaab01842525553950e0e0c5ee55518d161a8c43b88b70e95553e60b8bfd186a4bbc605554d95160e0c5f05511843a190a8c1d5112305552e78f8f290e8e3c9aaa4c89f077554b66b98d690e8e35d2a8ec6a926d9546e0dd81dcaa230264235951d2a5a546ca9a92650b9a098423187450e0e1bdc38495092a1a541430e95110d1a551649b8874aa3b16f42e6846b08da098404c8463031609bc3a295472a3a00e427c80a9094a0414aa255478e121bc4383807100ea253c4ac8969127625bc2bd861d0e1e25043468581251d551603082b0aa4329fc1c18bd4a307460ca8f918308d60264a90894909ea5472a90c26f0316460ca9085cd08da02642528949081e00e2aa1d2d30c6955063879052aa7f4aa441688730a4a1bac346553d97ae54ee1c18a80aa7329ec1c18bd0aa6f2a14a93c38317b5460e8c1952d2a4d54d610082d104f554ce22295318cd61a02a97cbc906fe2a1aa96c0d301a209ec019818caa5704540a0552788d654848c19526944b16145125527813254ac1649526aa5709ec0159529837603a2a93c2b103f609eca92c0e303bd460ea9085bd0b9a11ac23682610132062c13787452306547401c84f52a47103c25251838e121bc4383846300e201d42bd952309a624ec4a7896f2a1e25644a0861d0d1a177c8c18878aa4712941f787090e0e24ec4a7950f12b2250430e868d0a124ade95b8874aa4302a4a7f551f97820dfc53f551d84da0624074551b85a64dbc0e2802901d1546653d837f1779545e61586b11871545616a86c0a30f0b548c355138e1e1c545db55118e1e1c54386834d176d54365e1837f1501540ea869502aa1f162c2bf8c0eaa1b0e0c1bd8a74aa170d4c6f75509978e541e1bf8a84aa0b2a241bf8bcaaa0729dc1bf8bb8aa03162c2c68a16a9ff06ec0ef54fd91ca0e0c498540b81ea502a3bfc2b90efd49860309260a1df06c4877511181de4442099c04b026553ee264937ca74b1cfc9d2545f8e2e517a03fc0f500fd50261ea9408a677022c99d537980d64de29c3c4c1270d4d1607a9344a4eb06dc93a43a7857e0e9aa7cc4af20f51d7e07a875e916303cc4585255820a4952a32c04728c953de0d9817ca7bf1c2c9ef449581fe12529bbc04126ed4dfe25c937ea42703c4909536b859a4daa7c1c5091f054e160e09384a2d704248b5523d81e248f2132c2bf04c922ae25a88aa915312c445448998582226244bc06d112d224e01e8892a617174498554e58b9e539243dc5cb10f5530e10194c2a9470184a51549b8952526a4dac5db1369457e167915ea9eb06f40b0541582365052a79c38f216146ce0e691b2a55f173c95751b981fe46e2440c0ed1101524e32994929f3b16747ce41a980ae06a2a78c48f053e536ea6d94eb016d53be237851129db0f7429d54eb80460094a74c27501ce11baa73c6490ea553960c385c2a9c71d0ca70c18729bf17043818376a9bb1d0c94d54db81a6035413a94d9806e11baa66c4cf05aa03a24adc4d90c0524de44f873290f7061ca4f481f83f2092223ec31f06890a4ea668963052611f449b869b29b111f640f94db12a20244045847d103621c4a6a481fa9b62544a6689630122022c4ad893709b2252c43d881f08fe0fbc1fa87df1279256e149869b1236256c948861d10ea0a2c42f863490f722dc4518293299a258c36484d30e8621eaa6dd4cd12c60a4c34c94d992360bac47a487ba9b2185c2be85ab0b3e21eaa6cc5dd0be225c44a187190e91535e9e991e2a9ab4a444ad54cf8b3614d2a66c74312b61a444a8929110f22084048808b0d2624dc23f83f5127a0fbc43a889f0a2214d42be85a90b3621ee4b5945712851f7e2d294d48527022c04794cd12c61a54348891b12b62544948887b0fbe0a4c10888f4a99b256c4b886a3299a533c48d54d58a224b9aa69c3bb12e1533e47a808b011e533ca68887b10f21f7c4108293070a084447389510d2e24dc94981d912955346048808f0d1625c2a67c3811265533634c869512a2258c4ad929110e6222436654cb84224beaa64c2cb049d531e10887cb84ba4bec42e87ca8267148c09954c58066008411254c386620932a60c1f9049952fe3688ef90e6d52f60798752a9771c0c1a454b98eda45ba779c3c91de552de1e69494a96b0f4c21454b381fe02e2a58c4c905aa1afa3a9c8bf0ea54fd60f893f4a95f0dec50254ad80ba050231bc3f50c6d52ae1c28b48a953174429b4d238e3a1c4c38c8d22a94f0ddc14a9086a8d700f4a3554a5a7861b32936c1eb0586) (ReplayFast.packedGroup 6 0x437e969826b21be55d433c94aaaaeb0e145a592c90b9216d459f83750cda162c1c395751685450601b80252281576e30f86b10d0d437e969826b08c6576caef85b506ea0ddc1c3831f2bb218741c294ab16962ccc38d90df0d6219cc5a155dfabb609acaeed2072955576e13595db0b92576430e94eb07ea0e145a58b3f0b16553aaedd2d304d6118c3a286f706e2576430e8387070a2d2c38795db21bf437c3a555db8d6219d45a155d9870a2d02a75c3851671537e1c194dea8ff51fca7594db2bb54b4e96995d904d651fca7594db14f6173caedc1872759576613592d32baf0e1459d52d384d619ec130846325a64c84542932114f2298c54083f5251218de43a887910be208431b829108fd4b4e135867b04c2118c96955b3863e0ea41b952d3a5a6556e1c28b44a5a70e145a092d3167153a61c08b44a9bf0e1459b52a1a54219aaa3fc033006a53a28a0c3eb07ba51fa2d9c059016909ae13593210b66537c90385b506ea0ddc192831f2ab657648a083beaab70344072846f004a02d415786790449537ea6f826b264216cc8a09538a9bf537c13593210b66556aac8c4bd0c2d556e8a09536a9bf56cc13593210b66575cae694df14fe4adc37887091512556c2be85810ae229f2a6fc26b264216cc8a095d92bae57341c195db0b924adca6f86f70e1206241b883bf17be56442be858127a62f4aaedc3832b6609ac99085b322822f52ad9c5b304d64c848a085ff2b65576606980e7060211bc156802501694506183905905560ab42378059006e02d406980ff2532450436255d78e0616f41bb55b38cf656caae9c6b117b156ce9909521264254dc990959304d64c842c595b32ab72a04545955b14f1573e07f80b4ab67162c1c1959197c22f5c5e7955b8c3a0fd4aa7c63320a242da419c8330a5954fe31b93d5a7aa11fa9fdca7907062f3a95bc5c90e8916ce33d85b2a0b312f482c481d913e4f82347c51f031617022d9d2b704de09b4130826b2b9a118c347881d17fa300c9448877116e4fec60092070b9216cc2da8bf72b2254fc358867317f554fe5d3871b0e961d241c385df06e6556c5fa53fb88c60984a9f8bfc903b09bc136826b2b9a4c84ae98a85186a2fb41fa95cf1866481c2e485b30b6a305cac893fb103a19cc61453fbab6615fc3928c0a903b305c5f68c35150a5734231881d10a222cc9fd83730dfa0c9c30291df0bbe15ec60553fb986a57341c383ad26da553c34f929927f6575625e846eab9f0fd438793e31852573c2be85811816145cad155cf88c64aa440ec81d105a573aae9c30704c2118c944887510f2217c41095d307ea18dc23f820d01360ac2ae9c46304c24a2443b88b72b9a2fccae98bf1240e17242d985b517ce57543398beaabab09bc13686b10e2e4db43a483870bbe50641b9955b17c9574e231953fab1a4a22347c46304d65734613953f184a481c2e485b30b6a304c3478673183d1a3e610826f04da0984358868f0e2e21dc45b936d0e920e1c2ef941906e6301caadc6fd064e477c2bd553f8cea309c3878c2104c2118c60f95450d1d4ade33f92b6a83f0fd484552b788c609ac99082612a7209b404c95932a7e1724a0f955b03124fbca9b95d307062f3c5eb92b717a5574e53c8a8114fa4ade1fa92890a12160495b55d194f22a04969c3f525a554fe231826b26420984ac995392a7e2f3c5eb8bd514ee2f6c1fa92890b1621d443c882f1042573e296819508fd54feac995372a9a0e0c3878a79150229fc1fa858b2a7d5656aca8c34ab9b0f8c262846eaab71704a7ec70306e5507e1b6955aa643173c98fc1872ab509ae2e6826b29c21734964809904d611b423585cd29be4c840c4818b29fa442498f941f05560ab40fe848706e20b6c372541fa21200e405782aca643173423580990e8a0c1c99086f50dee0aac15685c106e202bc0c483ab283e03a298fd109263e03a2ae5c48d0e8957263388956ab8f175c24092daa9af535c2b955c58e4619aaae1c7290cd5570604c903d0a6a14dc1ee8135007156fe50c905b176d53b604c8039027253b2adec0e5077d56ee43a885f27b556e608a8138ab6f0b2413d55b5838a0ef2ad9c57d0b1a15fc2b88a38ab632f041bd8bd4ab5f0d6c6cd55ad90e2221aad5c71b071e1d2aad4c035004a04faad3c3ef136956962298616ab471ca42b855a18e4a15c2acfc52b2b3b20cc431528f8e224a3c9e5559b95060e0c5ec5599ab0a5526aa488b4ab2f1bfc37c8570ab2b0e3c5d8559395120e0c5ef559187525062ac7c4c90d8156363879544ab17162c81f558990e6561e44486caab0b1c5c3548748ab074bec3668cdf84a6193266cccd919bd56063549134aaff1c942d18570aafb042418a4f299e521b247914cd98d523362683c6a30d62341a66dc6a30d62336a9fdc3e9006a1c1c392857b27f60c7c0af557b8d461ac4615557980720c9cabbc51b0e094b4e30e92d30c6555d635890ceaad74b3c44e556380c20892aa3d04329e554c607b9188a3070094112514589d2416626486e484d709ac8c147678ece14b2135c09908da1734058956b04d606ac2e0851f20b20ac40fd805d2ac54166164827b004604fa135c26b20b255ac2e6846b08da06140c080b1228a54c4aba82b0aa635454aa3953501620b248d1827b0212082425292070e8a1bc4384843f2a61)))) (q (q (ReplayFast.packedGroup 6 0x56aab21c33506e157de23780252be704fcb3a52df86ee4b7c1b952ff85da1b3285ec7030a3e5814011964a883719f420d46cf8d42342220dc1872c86588cb4390bd186e306c5f884d918662d2461d841b0d46177497f95b3176a5a3c45b87650d9e0bac57052ffabf242f6af99643030e588cb43841b0bba57dcad992ff0b1642f4b34955d17e62edc26c8715212159a6ad98bed18ea5a2a85ec1872cd2173c61c870f217a30c485f96011d0e0e1cb468c2aa5ff17745f18bfd18064bfc5ff55f78bba57d49d695e725fe593aaf9d64317ee57cc0c395f72d0222d444f95b3207e2eaab40d6432d0e306460b841b2d023072b47c6a30e361d22b46c37506e61a7c84a87030dfa19acae685c4ad17136484852ff8e1e4bfa3b5c70f0ed658cab44c3bf21455a1e2e792c8ad0b131c237441b830e173c20d85c2ad07177495756818bba58cab3fc6a305da58b2b3ed6291df24f82b3dc671185159e62c689fc8faf07b43ab87d7228d59de3a887fd07f959d60d580fb016d59ce26c9630a6471c243129322a51b4a3439956718e361d2a66bccd70b2228cab37c2eb2c5959b619283708ddb1c6c376566b8d46411ab34c7010c525812b25c13f2c95599e3888c2eaccb2cec1c08bd0ac4f035cb135663898e17f2013c095004e591ab30d63f06e1597e015820b04e203a2b2ec095005e5812b2dc70f0e2a1c44639565382c20d0ab21c4112ca525364a689492c8559661c08b32abcf579c59c56578c3e1a843445655967a0e045e956538bb2144449f887b030e14d42e29627098e166c2fe5651959e0e0455d564dac9a28342c48c04ac9f2d1c1c08bdcac9b16442c28a0aac9758ec0df8372ac930b2407e8310ac8f0dcc1ba80972c7d591604a809706e9590eb1f80392c83060cb02563f864a0c9c01c563d81ce0354188563b835603ec0f25639804602dab1bc26106e958d61ee846eac671a8c74354cf8a1e1764a675467a8ce42da98bc61f0d624c5c9b652ff8d464bfab18c6a30d9558be28794cea7db0ea418f93ec926f24dc445562da69a0eeab15c50f0b3a14d2b14c6a90d954b2634892c8ac4f038c0e690a2aa8b0984aa256258bbe1614a4254db8e4e0c7c1b88373212a05fc0c193eca8ff173c0d594db08d64a1220dc5cf29c251fc34b841aac471c2434b9054ac43177c30255a18a1e568263ac70f0e2a31d2b0fc67f186557ae3499206920f09ac2e5887b120e1c2caf58744aab7556c54249078cfe241aad0c59d2b4157e6afc8bdeac3b1cac3168704ac372d2c1c28a8aac3342541b85617ac0a1bf43359607212a0b5c1ba560586ee0dccafec2d304e957667eb82571d15568e3498f78aaeb0c7c9ef5545870e0dd2483c26b0e16172c43d87450d2a241ca6ed4ab1511241e13585110b961c2c3a286932b9a1a4434a887b08c6241c5408a631516551454194dd14fe57f42be85852b4629f2483c26b0b961c2c3a29605070a09ac38585cb0e8a1a5434885112bb2537459f870f120e55d429a49078afa166c85b8b3d114a177c48356058d2a5812b0ac21115c5584e8288730a9bb13f4a6e5611863e0ecc1b8560f8b961444030805d0a755836383831f0e4e1c1294cc6952531551638795452bb5423e84790b6ac171a1c86e8e86aaeb0fbc9aad35527b54ec6aed90dd2c014eb69d68b4490c74ec443154dfa9be55d2b04cbd907022d0ab03c2490cd558161c28b4aac070e1c98255f7abee2f52b00c6b10e2e1d22affc3f5259d57f630e90b7113a21744398635050a4a22afdc21120a54b4e1fa92d310621492afcc381169157de1c08b3eabeb2d2c1c08be0abe7163c50654e381f602ca144c12b143109ae13586950d26538c14495f196760e1453d55ef82be15eaaf6c26125110a2613586930d2a538c14495eb950a1a54aad553f84c24c1a419c83310c54b5618f930707521c9c1a7909506890a2613586950d26538c348846325aa4c84af583f50c6e4a2414482852a7d18de1fa8636abd71a4c1c28a78abd30e1453955e787022f3a96ad2d504d557962ef8748a9c71d0ca3f94e2abaf1c9c1a78344a6430e1454052d58d261a4434a846316822ce41fa86750d2a1a445a0861d21fe4b52433c86711351a3e30d871120a516d62c58c1484d709ac99085b50b9a4c7c53d426b84d64c84aeb441b8b9a1a3c235818729c2170437f8703210e0dcc32182d3083609d4053802b27b1578e18f872b06914c862da85cd25924c82af0c51727a55636082830d01c60772990d3212b1a16d42e6931f0b9a481c5445321ab1a16d42e69321263e2a129d6c38117b54c86ac685b50b9a09acaf184f70c2e15f499095e108c64eb2af1c5cd263e57842318a7f0b164eb630e93ad292e18d2af0d321150157761c08b40a75b216c430887111464a2413094e1216e2a2a053c0a72759563613585b52ab657642e695dd0c3a118c1c28b4b2bc2563434355e18cea43faaefc729086a15c2ae9d5d317c143fe87f8b4aaba330743588c14aaeb298c1c08a76a5a721849ed51418e221cca2dad2d329c216d453d85b504d6575a86fc69f0dc916d696994e104d6437c04c84631516298c54295750e12450423780e70cda2a0c35895db10ee22dc9b68387214616d43a2557588c62a1453c8a8107ea1874ae893d58c660a249ea54e18b9e538286fc26b21be556a9fcc3e927f1) (q (ReplayFast.packedGroup 6 0x173ca3f92af0bba1c0c2e284632b7d551644e889b10e6410caa29288ab7f18144288853109e21cc44f9043251256fcaa2d545217d10de18f8327064a1c0409b8039086e0664b0b55bba43e1a72aa1d47f0c6e176405383250e061b3c43d81870b8a17e4a3181370bb225a4a4ec59b2b8151fe053947d8e065af2a31c5d90a7606ac24594eea71b1ca438291d38c565272851c6930816474a5abc20916ad029e05390a3182d42f60c38372a147029c59f90a3217a1c3c99ccb9115ad42f60538c1ca147029c3678c1a907b20f42a8508797222b4a828c6a305093e9e1088f9497231874afd48af8e1e44ca39ac70f115d029e05382090e69248e82886348e9f0ae407b90d68e6b2d5c5c88923030e0dcc1bb818704c21b3c39a85852a1e2fd239ac3870b9e1c3cb658735113a226c4399043251242fc23185dd0b85029e8438fa70e5a029c385850f2145029e7d390870e9e061c28b92af0b9e0dccb0285c50bf617e41d98023005600dc23780a726a53e9e5ab8fa71722061c1b98387217a2cf486ec58525d942f60c38373070e0e04b2a92ef17a1421e0c38373037e4b7a7d3cb5712452e467d38b91041359740c390872c0a0ddc84a82089f4f18dc3858fa71722143c39690a3830e4e327d3c1870c6e4b7cb13887a972318dc5abc5112d7925b62cd92b4924718dc6018c351696162cb0a886492431d34ae696168c6f4ce43678c1b0d9e3e9c85e863712da1c0c37b86fd0e020c7c5ab86cf172e18744918b9f030e173cb5e92b30b8a1774b1385f908c64ec45c8892121460dd416a8261212a43743358b9b0e9a5732490c92312420eac0ea80e892db1b3c491818706e60ddc8439605070e42544b68209830e0ddc1048373075a4abc2fc81d52cbd25b65cf92ef170518de85e8fa728c60c7c37b87030d9e30ec3678bb50d9e30cc30e81870b9e5af495985c50bba589c2fc846312da18dc5f8496d92d225b40ea874d01d230dc1d5963721b9518e85e86cf187630cc30e818706ee4254b0290870b9e5974b5681872b662ed41bb820904c20dcc1d685cf03aa597c23585c529ca1bd42ee874d21ba30da85ec6cf217a2d229eac69309494ece3518878a1bb1a8cb4790dd0d114ce6367841b18494b5689d84dea17b0e043678bdea0a32184a31463787ea18dc9ea868c850b550c444885d10e6249c14296be9f5f56ecb5f486590ca1cda7d5c2b528f93e9e3678c009f2b1cc4432d051124d1f462c7858114691d36349905484b721943e8825a8d9f106c3a686cf18253b2e9d988868d9f1d343678c169a1f032c42485e89a0f0c7cb0c847c98bf0bc4a5289268e9f00ccb2046cf8e9a1c1c0c385cf0d9e1c949cd92af0a2e4e342ee85f90bf6475418f8327046a118c3a7815f28fe57ac0ea80e907560dd4130928910ee22dc5d58c1d2d1e30623a7d2af0e0e145c0c38725271a0c7c2e785fb27364ce2367c5cf030e1d34383841b217a1d1462f96bd0d3a1bfc38181d52cba0dcc1bb9605070e0eb41d58261212a00ac074846b29ca177426784cb2b8a1b3c3a78c1c8d9f341c3678d0e98bf061cb5e87032c0a14442e796c92d5920563ab84b5102a119243cc211124e4f0caa1485f8b3a4ad23a6c41b217a1d34392853f25aa1c1c0c385cf27364abc28b87450bba17e42fd85c5271a08d42318701064e057ca3f95eb03aa1224242848f01d25b140d583ab267e0dd4130909505aa468c62f885f18422eb4611868b21ba5a3a42fc85f168a30c456e82eb04223ebc7658f951f563e9c7a18f850d5a03c4450485fa51221d443c887710be215c45b8605124e56b41088b332d1e2d1aad6c9e30b1a2b4a62fcc5f184d51fe39295cd08de15dc012859d2be5317e61a95eb03aa30e407483ab06ea098484a82d52b5a10d4ae2474d88365b1c613841b217a4b5462f96bd0df61c0c288851f030e5814015802306e60eac1d6838706ee5b3409f873d28fe15f4a7285dd25d61d32b67d61516955b361e48372ad93176caf556c7a17a061c2e796bd0dfe1c0c288965d06ee0dccb02802b2d5a0eb41c3909504c2173c0ea95eb266211aca7285dd1e66132cae296c72d925b2e60592ef17f95b26abd874fad7e43743a756c7987230d4ad6cb4b185e1a84aa195ad2d7d5b162ec962aad870bc436655438c3a1b34140828b2a865afab60c1691ec54c0638c86a32602181262fc7190e36317ab5fc61d0d11592eabd92818d4230ba85ec707030e173c94090bd0e4a4abc28b85f90b8a4e342378327004a0f74b3a962b027d4a062e781870e0e4a04392939b255e145c2fd938d063e4ce699c9688a71b4e34b025281830e4a0438196050046147c28885cf2c9542f685e96bd8b9e061c95985c52c4e598a85ec51121794a060c39281256611acb1385fcad7708444f154c78466531ab5cc61f0e3e1a84b5bc2330c99464e2729192ad6b106cb5856b3829a05cab58d5dd17ad5abe1a893bc87cf0f9c21c56ad804600ccaf956ab80ae04fab54c0d50bf952fe17894bead4f047c0b156a5820e0794b51c0e50a09432623190c8ad431aa4b37569f8d9a2224b468886ad3b0bac366569b9df242dab4cc5190e095a5e17594bead2b1a8cb16569388c60fbc24d5691a1c6201ab46c87320864c5ab45c023006604fab43c5df2b095a0642b889099831a8466050bd830e173c85e56698d46) (ReplayFast.packedGroup 6 0x484ab63c1fb04f14a0e0199282ad7b0f7401c51318e1e44c2b5ac37d16955ab60868150ad130c1c158566bab660d5ab33c2d304f5597e3418266acbb0d241a281c902c159067468ff704ae3f62843c2bf210d58deb3185c4a10f0d9c843562785b61b1264ec7091f2531ee64e838918f55866236849a93cb0d9c4f2514fa29e0d0a749c5cf1d25509e804906fa0561d1c8164e938a3e06147498f2bad0a1712749c5cf13261704237818520dd39660c085c098ab3a4c7954c458e5657cc3824b01988a3152579c03f22dd2bc65788b0107122c1a572caf315ca2b9a4fdc9fb1cb2509c7cb56178692585608f8704ac17034c06883bcaaef1cb4abb55f3864257ca67bc07301be33daafdc3330e0957de2aa87049cfb145c4c949fb93f639f2af9c32300712bce1c7839915e5574e16c824a9907176428885c5033e4b4262acc8307323152ae8cfd91f6e095474655c5aba62f6a4fdc25904a639aa490c9fb124157062ec903d007204d429b53ab81624eaa9e9d3d30e5a56fe3818344987b0e341c78c3c9d273a4c7ba55bb85e22b5a749c1691d2539f67e394271cf9562e02f813e97bf2f7c1bd8bca988b0e3c1c68c44ab0f057496255458e4e5512aaec5d5240d552608b81190e0955161918344a8ff07042fe546b837e0ef2931c5db24c54ce61ad83449327173c2df49919326177c4c8531f86f62f22911c73b202141461c6951c99ef01c406e83bd0685331e28f85c099530e345664ca18e660eec3898c9f8e2233da63ac7330776599a5bdc38d208d2dde1bd8bdc96e72e8c1cc8bb896d355247434b4f8756488a50fc5d50e8924864908ca093f727ec2c089fb0b1e287a51cd2b329ca28b628e846e89cf029c0ec84e693db0b2418844e793da139a511d47f25c5287651685810b1e28e24f6c31f13d927f62c48a2e93f7327c2c48a1c93db061c1bb960513fa09c427c49e999ca29342c18cfc924332a42c18a2289cf139c3a686f718e9139e0bf857d25c2139c0bf8b73275a24842c789ff13d227ec4f6838f2cd524865bd892116d22ddc5a74b7396e64eb25bbc38f208d2dceafa90512c9d27ce5b985810b1e27ca5b9cb730b1227c2516ccc70b1228b2273c4e72bf11216242874493fb074405344e7814e4ce4273492196f61a8c5bb43ad96f22e0c2c189fc82ff05fc0ec80a682ff0eb4490817f014e1754381946b0a6a14dc397831f06aa0c9409b840b064e063c1ae840320de11bc810931f0d8e13f481381990346478c2548f8d1dc63db499b80f108ea1ecc41484e0a63f1c2c2ea931eaa8715dc919857082ff05fc1d6546b875a1694053546384c2550a9a5c1870b892486afc867f12414b76146946a92432484afc41d7814e14440c39605006e4b720bfc0a7030e21ec1b9960506ee075c0bf85f300564cc2490d46312421bf418f934a9243029c2ea92070d3a0eb42738921014e1754add9206a5bb175443d92dd0b89550e231868ca9d3034c06883bea9b70d6c1a4535389de140c9a9547d8c3a1a1aa31c0a7075a169cafc494dacb61cc21d6c0a703b225341d686f70e9a518a8e8c14d1ed90eb64a686f7075a1cbc05385d525de474498f494da8fa31d44a6549d859a0efaa3fd3152d7d51f61d6818706e60e1cb27947f28fa53a2a3fcbdb28fb555cafa539b8d464d3485b536787de4f8a1d6c0a7075a4e6c0ec95f8a3a30c7c19386f70e06029c2ea818f06ba061c95985c50bea026423681672d12037cb1f8355007602b4306860f1dc64d9c8138f6d1f1a404c90991d1266d518e1938703014e17540c392b30b8a17ccafb539b814e0764053831f26731bf42d5934a875b029c97783aca63f1a743a252ef8be24aba8abc85d2b0d0eb61d6894d814e17540c396ad2c090eb64a683ad2bf105fe0bf9626907b1c6441e874898eb1a4c053818718ea00acb024c758baa061c98f837306ee075c2f985f526612d5e4098824929b029c0ec894c875b061c1b983ab075a13e24a6c4e71243536c1d983b509f3597405381872c0a075c01580e908d617cca7244e7814e061c0e892de886f1a84142441b89f2139c07442098bb214da053c0a70412106c6094209924225342ec841b04120c9437e8703086e029c0c392af0b8a17742fc9463026e4e6c4578c26929b106c21b80a70d9e106c0538437184e248495785dd115d2486a3e82088c6f187c344420984122d5c31b42098c6e082420d80a7030e0dcc1c38c2717f24bbc60346cf8b162fe231bc0a72d6910de20d80a70d9e3092053c437182e18dc05387030bb224842be8537026e14d421b832508062532490c9212a8518de31b8437014e0c7c59f8bab0e2a4ce2490c437014e0c7c5d58715183a187419287010dee1c0c0c385cf256617142ee84632aba4f5c60c869f1242574221bc0a7086e256463a85d9064a1c0c0c396bd256617142fc9463026e527263ac4370c6e31d42c58bfc98eb029c21b86370e064acc2ee831f18ea44ca843c10f22ad10dea3f9543014e10dc843539b8afa2704ae044378e064abc2fc81870b9e1714a31813708c617749cd861d064a562cb0593b12a8a1a7c21b905b118e527221bc31f124a10dc5d7558b8b9e25bca4e5087830e173c05387030b8a118ca3f92af0bba550c18f908716962cec59995452b15421eaa195bf0b16300c3879086ab7f029c18f9543030e))) (q (ReplayFast.packedGroup 6 0x7ac1e996f0af1b072c23785f1006a059abc5c3d303e212e4b7857898422309249bc9370da15e1e5d6821116654ede9db80e8aedb0104bb65785808245ba941d28302715e0e127824b0676430abc0c03302715dfe01e809eaefb04440a8577baa9204e293ecf3924f95de62e88f36aeef04440bd5775840e09cabb9c20123615dc68b882f6aedf194c382576d84b201f2bb5c2c310b15da62a38592aecf0f5c2588426aecb00f48b75763897a58d2bb0c4630b7d5d7e0e581649dcb12bc25c8ee48fab07b413f87d4aebb023c15a827f21ad5d6e7e9832b200d200e4018782aeb3283450585df14315d5e08081bd03c95d5610082d104915d4eb89824f023e038c0af57518e461c94ba7c24f01c60592ba6c2cb062958ee0de963aad9b046cb66574b80a204faba4c10103c95d1e26283e308715d160098019220d5d0e354951d05e22232ba0c2cf232215e2b9fd4932722190ab9ec3dd2d095cee25d84af0c055ce634a82aa8d5b1ab42f18748ae6f044c0b1573585b2093ab99c1c902c956462f995910b7d471607994530101089e03091c5044d59e625484e0aacb14242c095650a4d2de638886b10e9127d637f85c10b8a0facb4249f38b9e481a4f8c9f313ea162c4f84b7596f259e45c349f38b22163c5ba43ad93e60eb2422c5e902f61eac4224e878d52396a633c6a31d0e5a3c63357318d964f0c3194c8999120e6463156f9a08e5be4b16572f88e61b2ab7cc3872df15cb62eb84a4ae5740f429a474f895a06e43a7572990da22dab7bc51b0aed445e351870f0c3e0eec8238b692cde227445181b910e621b43b286890c9601b41af96f683ef0d940fb9117228d5c9e07b84ad21ad5bee30e886110ee5bec31a5589ab121a1ab92c0611db14b5e24392d6ae47160496654bd856e52f2b90d1b5097e15c2b8ec26d014d5c5e0dd818ca2fb019c8be5713a18609323f4c0f705f2138441487e8aae305ecab8916eae23530c21c83e7006e0cec126570d836e150cb56549f896e4872a3cc4ab0a8e487292bc09705a203a291dc4b107ae1092906c4772475481605a802508dd1e4e01f8792a2a306dc902503987a6148c1fd4f7d8b96527a7b7cfd90656402277bc0f30101392e2ee860491af095492b454b8ab2252403a807300e2152c2be970d1282515c44d904312de177c8979485070e1a7c46b8925069a1c0433589552c02256246bc94901c203742fe854b2e1a25044b7857d28ae226c82188d72e1a0ca48a848d780e6177c7b7912e8ec71c643b1912e8a975c7407080dd0bfa252403a807300e225bc46b870f28f242dc44d90431282177c8978e4b20723f947be8ef72e2e0b0c2a59711021a06d40b4814f03e64832a3cd71311af25244b7972111ae177c2c3947891af5c844a4971d25a226cc2c688d6ae4325bcb8e80e101ba17f44a0894900ea01c42ef82351c963df477b816911c15c7e95994fd830e53f2b8ec029003a5c7409f4f6f9ede3f6ab8ec0e101ba17f4014801d0a22172c2e0819902715c6e8068649200d5c6625c81eb2de15c4eb898948ae2f01cc0388fe506563df2b8ac0e101be1a5435f49b9a7c626e2b89c5850b222352b87c31b065915664a48559128225bcb878585216e229442b8949128258844b757118c9252127b7c07106563dbab87c5592e1b25244b48941046a177c4b7570b91c6177c46a4f7786520d5a7a7c07500e601c47bb8f4f0c923dca4bdc97b0bbe262a2acc72512d215643968949124a231c2c8905b0b364d242ee908c8ab31c9438689490ab24d242ee896912765c262c591328ab31564394872d0e4a037c06e8073124a25bc4aa9707255e0f04494839911e60d5c97e570781ba033c0ef49c18b362702b82c07500e63f4c2a78fdaae0701cc03887010df20d229c1ce6b0c923a2292bc0412706495ab80c4530a7505ce07a8172a65b4cb404056ff8b464d22b7ec85d10e64becb7dd6bf041a098415552cda16e4b3444e56f985be0f3aac1c61b116622d445b885d10d61d94ac154698d3251a432156f78d521c449e5861f0d1258a4b1684b30c9a07c4b7ac0f71f555bce20892daa1ab010c86a56dd8cce574aab0c5d32ac14bd638b92f480ff12ac03f43a783620e9a931c0b124c54d2e2e7934aa147175c851546581de5192a27c5c92db9331e2e78cc6a5b7172c96d46bd822653d21f4c3e90d7908de0358236874b0b1c1d2510580d24412855c169215549be034926e893f0954a27449d893e1d0c24e56f18c924464a0856ef860a0bfc07456ed820e44aab75c2cf26c15ba67928e8d02d23db2b73c2b1055e0bfc13d56e581c6039436056e38126026425156e182b60d22abbd5f32aed5b6e37d86fd0249009e04a809701ae036491380268eff03bc3bf49938b9e264aab8c7ab0edd499e0e683bc9327264c2e29267038e03a27decfbd2db63f0a65cc0d32ae131ee63d8cb8ad330dec1c78ba09a471cb4b4c4c9f9a46327ab6fc37b16695b762f892e4ad7b105c252560b8e8e3ec27f5c1bf2c1607927d1c095012e0dda76cc0992d793b4e0e683729d9f3b3c7f58ed9050e3eb2767cecf04fe0a347694ecf9d9e0a0c7d156db8e8e3f02b6cd5f327b95b5e8a185c32dab13042fe56d387122eda663c185198d4f7628b93dcada347542e156cb81ce5b2ab66c1c302c143ae07190eaad97035418652138092) (q (ReplayFast.packedGroup 6 0x5bc0b48def120a35f2c1bd5af060e60dcc1cc70706b6354ac1bc4712b5e59e414a93a50e0e0c1cc1b983908ee60ee1ad8de6b0731c1c1ad8deab06f1c1caea835b1bd95f3e02d87090e165f3ac17c473246a1a0cc13c8251026119abf3c32911315f3e1ee97ceacf30c1c9d055af860e0a849d0c7072b5d48d623996789c471c2418486952212468c04993a087e31c1c183835b07e2609c0108029005a0c247119109246a03d40768ded1aa613a40d180b4a46b00a40168e2322120fc4c138709298a366c0208309060e09f4253870b0d8e04f492781e5031e354c2ff84ef013e37b491a87829c47609c38494c51b3601041f881131afa00a401680330de21bdc385830104fa039409e818f26d6068c1a38de51aa60924076809f1b621df412a832b0f8649b21f8c029005a00cc37886f70e0e1bd41848301060e0d6cbf38e23024a35f41f880e9038a0d1c6f2824914020cac6d843f19c465f9cc1383070e0e0d6c38494c51b3660bc6f786e31bda03d41f84e23823606f4014802d2212129c183870706b63644c1386e31bda03d4033810b0e820c241808e22afcf609c183870706b660d43718ded01ea019c085802d0e820c2418081691afa046c8e381bd1b22129c711c1dd031e06ac14b8dc5244e36368778de4920b06f489243f1b04e0104253810b006a008401987090e160c0416f827d0d8e111c8b7876d0ede1ddc3cb90f310521384238841f0db219d412583f11b1a360c6bc86492fcd0fc61f88db71b6a51d42398dbf098e36e21f8c7b90082019c385825503d6085c7118dff07ea0fc448287549c4751d4a088e091c4611cc2638e16aa171c1ca85582f860e60bc29f97bf306b1c1c1ad8d66b05f609c1848301060e1a54371857d021600d40108029005a1d04a87861726c20704263982eb06703d4271918122dd60c61eb88d6b05f1c24383870b06b607746f68d67031e4eac07a816f0f26107c6f35829af8a5efaa87d7c52a1d609e0108309060e60a2be2c7070e165f142bf858518015f1638398272f8960b66f4854f1be15eee6c18e0d1ada5eecbdf582b8e0e0d4c69b5829a0d26082c13c5811835609689d84e0b0474e4c9c882aeb0431c1c1ad8d36b03f121cae653a5806e00949d2581d81ea5e148738d9eb0372cb49379819802e1092c0bc377038a0dc2144c2891515605629290430dd21d22655c1210319321e6438c61071232aac09c05f022604fa9d1c6952745604626c8608b01f14242c08526b01b1044b1752bb8ba2169495d580b8132024c206849cada3036c06b8099012a5b42c04c69b20a93c7e0b48f1ea22300f48884f0d82d23c32715ce2b3012389c13f8e2cb0130a0c1438e56b00f17f4c02c5c90b89489604b8095244946ae28785990aed39e61c78e84912f225c8d594f69c5738ac72a828d1cf15ffe351966eac271a549035177ac264f6a0c2c4a509420fbc23193d0830302c434d8185030200e4bff91772791600ec00826f2cc1600601c818b2c8d5ffe34d82ff2dde11ac2df91b70941544634c841d2a215ff615780fd01695fee384890890df1c2443757f99bae10fc6ec57f787ea4f6abf8d7f118015fd62cf85f10c2d5fce08681b702a15fc61fa8bf0afdf063c7e457e7afce360c6c080f51f95247637b802f012e007c0498fa3274a2472a87c7070e16543c5fa57ed879246cabf5c0f501e63772bf4c10d02a55f9e6c386e31af508f60f5825504795f76bee8bf8afcb09b41b857e3870629f2a87d50f18095f8656b8c1304222cfa437c2a104411da63b4886eafbf201441f57dd84222ceabebcded255637a2be2c70b17ed5f060c395b2af7f5f742be97bf0b1e16443a086f10e161bd4be297c10ae25f6c5fb57c18e1617c45fb57bf82de1c1c38597bf2fae5f0460057d78e0e1c2cbef852318015efebeb97beafbf1c1c0ec835b1bce115c69b57dd8afa1c1c3858a092a02282c50685f10e821bc437a85712fb7111430b57d9a35a48ea9f7c74127de03a2bebc7070b1e04ac54457c58e16282cbe2858f17e9520640681eb056e5202beac1eb2fa70adc11d57d18bfe14123fec8050ff94186255906124755f3e245841eaf9b124493f4fc981e248ec23a8fc8af9706d4b5657c9887e379abe3c0f521cd5f163838c0eaf8707ecb9257c18e0e163460d53ef8bee4fba668ccd10b2228aabdfc7070e163002521c58b0b1e290abdec15f00660942644cc891a0928de2c78a36a073012c81c57bb8a8e150c70757b98e560d32bdbc4352b855ade38f96b6a51b187c350928caf6b06ec597572f8d425cbc9e557b385be5bea926c70b2499488e385834506920724b0b93df02c140c69119030af634b3c95457af84de0ddabd6c10103bd105e2eb84170a6955deabb8038add7133cb7548a787321c54b8788a707753b4e0e38ed2af5717342df570f84665c3abd4c70907c2126434c938e9fff12ac2578ffeaedb5db412c977092171c2c485572b8bb25caabd3c05f20fd5e9638793549f333e642e885992f47017c29a57a18d461a22bcfc7150e655e7602e90810272062c1b9579b8f821ee410a5799822a04642e056ed8bb214eaadfc6a90e2e424a65ac09705aa5bb21f6c46d07d9320637d95be98a332d4640839918a1539e25c94e68ccb0f34332579781da0202bcac2d504f55e4e2eb853caf23041c30b578f8972) (ReplayFast.packedGroup 6 0x2022c25d0e5047d469e15b82bd1d4e469c7525849895612a42578eaf1d623ae432b9746b08f095475483391d454c9e1ef9326b08b06d4c20cea906723a72bdec1cb02c15dce15982b5056e0aec7528ea32ee63ae2b82c25303d60adc07b84cf09923adc7588091095601b4b82880d223643844048239036e06cc194937b9d3a49a474f490580da3a9c07b8259008202043b6880521e6241475182b703d6498411c8eb90652133c2648eb71d624dec91d81b7036614fc74e931b1d3d241675380f704b20104040877710521dd43f3876d100a129cc20864530863ae426784c91d6e3ac4048923b0a7e153c74e97bd2d9a0cfc74f8eab03622412c21cea704b203dc15d86c927260be413f8ea4b083129c07b918d1d62132475c86c905030a04271583f80824e2abc2c3c71d5151e60b38e9c93c341ec75182b700da117c22b8eb51d5a0f4c75491bb20d63a8401d845d03d6094c75984ab01ee51e4a468807101a3a7c3dc90e104720ca41958eab13c20f2498c8ea4a0f7333c75c82d90cb2092c011906a999f1a7c83d8e9d2f0a333c753578588ae3ab425c95fd243a20348708101210641a475080232f0a0b2c12586753077418c75457859a923a8c162864903d60904754832b079a3aac166974b837e5252667c10120d2115c75695fd0972009422f8eb508ba4874759911b0d9203dc41384e109c611c46858601199d41ee9d28eb9020206f46a4907b1d4e41ac00f974b01ce5254bb1c3cd1d515d2e03791a123463a8c63f8ea4a0f73ae425c95fd0202115c75683d3084a446c41384d3037a117c36480f720f63ad42718d0b0bfe18040ef8eb70b7616bc0d55705a47657f629f95fd1d3a59e60de915aabfb151c22f8eb4a71703d4040487f84fe094c17c4811a6ca3a8c0fc80f71022208c43f911b109612e403684e3050219149c993891d4a0b5c9c58eab036a3a741268ee586723aa2140c4b91106463421582811d6217847728eb68fbb0b0413387dd0d6556be19a8ea8a9330f5c1ea8eaf08823ab2a1fc08f287d4ffe12982571d4238949d3d365274b11747595365a4c246ec712532b8c9212e488d87c3084e0064a08526181ee0b1412b94e689031204bb1524783823ada8f7c2b700d6441c3f081e903e209f4afe8ea4a33352647545167800600449235119a3d63aa2881ce9d269e466279acd490e893b960d684ab1dca109c88d882720f611c4b4285bb006a3a7c0d881af1d563a7419f815e9dcb35241e883d32d0a3ab42e693648d6b32c4754428187ae3ac41e98ead0012004c1e882bb0d9203dc255806d0f1e1e348c488290ff21f6c23882810d661ad432286491d463b9475b85b724c23a8498e93931d493b9607b86c909c60aec30087471d6a3aac22a82d71c4a4e248be847f84b23a82140c3d707a60f6400c801301ee12ac036847f103621c4346828122060dec7d54ccfad0a3ada658c1ad23be046c0b28e9f03623aac1e494e91de531fe22b8ead089611747578ee50c920f4c88c88990652432a4f0c1ed04fe08524eed3ff22ce4cda32ac655274d276e4ed89dd0b162782639c58f0b22333a628c37d07022ee2627cc51192a0e246394c4198de32c41c48c8e987f30fc627839918fd30fe1c7838d187d1576628838f071a31022a9c55d0aa61c12760c5630ad2430a63dc6672e692c065808c7a9d773aec143827f1d813aee75d82831e852dd64f88b749e5f279c531812b167539662e78e589c474d447974d0b9a163cd423b8eb29a1711e42398eb099c3342c2c68ce0920b0ae48be43f181ea47bc91a4309860e0c24c10830707e2241422f950a920b0c1c38383f106a6432c6be89051ace01bcbdf85470a8637a46f881c11c450fc6383830706b60fc422f8dee87e324146b3806f07e25efc29f94f50de21bdc6be83470a8e150c0df8de91be2388e2658e22920b0fc448252279a765f3c69f4d8d899a36328e1c70923853636b6e8667006e10e2482c70b2e950c26383830706b64e9414b8093120a0fc4383870b06120c0418396ab306a37146c68d7d244e07840f29829031e066c0df8def1b2237942d683670a7e4caa913c6c7244e13f42ff816900821d046f680f52b5e185cc199361095601d46f452278bfe05a402086c7094e13bcc198dec9b1b37140498067238e06f4253940503ba13bc0c7819b1bda364491380f5021e3632ad7c0670c1a37c425695af0eda5e12ad7cdf1036e0434047879710b25ab4a3a82bf057a0b04b828de91bca37cc266936aa74b0c1cc1c95af06120c1c13e8893031e1c1c385835b027a4e94c1a55afab5e03d434a890500821c1c184830704fa0d6cc1c9679013e1df43b8808104aa36c4c11c675304559e6383835b0e16063c0ee813d306a05a40de8d7cab5f1c1c183835b0dc637b2a8dc5472f7d4e960c8951b1b212416ad78307120a60e29ccc061083d241648295af2cf20a549d28709273e0fc41848301060e09f4363983f273211e4c1bc70730754e6607a87070e164e64440878306b64cfcc1b583f81ea1c24383870b00c2107c238939911021e0c1ad958b306f60d4414816909c235f425391c6920b56bcb3c8295274a0fc4384870b060e09f4482983700c2107c23884f31ab660f60769398b06f56bcc1b86e31ab560de18383f12cf2241413e80ed306e4e62482c7070e160d6c99f98351bda))))) (q (q (q (ReplayFast.packedGroup 6 0x111c225843f1d6a389475693510c020f54c1388acb12b132c75b84a7088e112c21f8eb51c4a3ab49a8860107aa010c456940b104a09544098ea108ce07ecc49c6831d49221625784b9096a3acc7578eb101322212c47c4af058e2022c40ceab03723adc0829880b10f01ac752808f1d561db43b8885926f23adc75498819d5606d474e81b11d3e046c1d283cd02c217c40f2516b859245aac3ec2571ded491e3229246afcf0b3c36c983aaf0b61fc2698eb11a1612a426f565f874a4d8e1e383bea2570b3c8955063a0c63a8c43e93ff1d4d418e02183d309721914213880f0eee446c036857d20c63a9c079825922de3a849a790f906723aacbaa8cb1309a3a92831c3a51a920b2ca5b487d93c2389408483a51a923a8c43e82551d523a849b183cd05470a8c82f81e490fb1b8c75186451d52418c9b182c904fa3a9443e978b0d063ab42408eb0abfb57f40dc8eab2f0a0b341d28d49292957f6c3f84b900da0b0404780cb10b21e3c839876d101e597cbf386491d464e44a648ea10652010404095fd1d3a153cc0c9150afcf023c16084b92cbe01b4c3f878d21c21e3c40783a50eb261f42158e9d0a7e57f475197e702c9597e036987f0f1e203c1d286450eb261f42158e9d0a7e05840b28323023e611c99194c51d414cbe4548ea4a4df0b04b2f52478c92457e9c98ea2a29749bc21243a5a2963acc1d284ad248d22868738eac874f439cc4643a5a2963accc3f88a1074a3a8c0d689e1037a06ec0df8e251d3a3a7c9978eab011a0b0c1958785220a095c75483a71d4e457c75c587f81ea6102450c8a11d5e61fc2258e24b0ff62041d28ea3058661fac40c8a11d5e621cc40988d887e3ab2c40d881074a3a8c03581ad0086439cc46876d04661e5c42c808d001e3a7c0a781c31d39621ec4388a19142623ac48c45f1c4922868a58eb309560e9475189e1037607040df8e251d3e3adc75580f50a9e2282936c32b24d9452e8a5845d1c49452e8a5987f837e3aaa8a5d14b311d51162228eaea297452c22c9880a2970e94751832b035a51148a581551d3e071c75b85430a9e61fc75a5445874a3a8c071879f21c2624412b8ea7288a3aa2c48c3a51d460cac0d680e31ffa49b486c80f31d423a94753916b852a45aac46d881074a3a8c03581ad21fa023474f81c3038a440c755588b84f661ee1ae817cb0b703ccc20c9e11c490e960de89e107495076ad78eaa8ccb197c12543a58cca3ae474e8e25074e0e92332d88b01a2008c8348e25248e07e4750804104023a940478203283a06b406881bb037e3a7c1bc8eab1d520d9c15f89e50cca3acc07a96dd895a45f24f2cea51d423a9c154827f15791e2625b987c874b06fc75581c11d6e06ec74f80e313ca092c124988b0c8a0ca475c90f509760b1c3cf87890fee212c07983a493cb06fc75581bb1d3e5074101820113ca3a92a0ec0d101c661ecc2d941d2dba6102c3dd6dd1d3a0344071987b1c4a41a40118ee5049161eeb6e8e9d01c60e9c75c8ea930f60ce440f56dd81c6623419489e11c4a616c1d38eb930f606ec0e081f927124cbc75b96dd0c8a3abc8a8854f096e1e84407842ab11b03440718249004607e4c4690691c4a0e9cc3d8eb8b11b038c124802301a241a4c2d588589723ae2c2dc1ad01c63894c42938904964e4c1278ea130f63a941948259308e3ae404782c11d4e3a74c4691751d66616c07a81bb265e4412c42d885311f06f474e58858cb23ae432f8eaf0972623cc429246b11f389406880e3049207e475082591d4e3aa4c4683150ce60d4ac46ce251d5209641e68ea6b10b3abc2a78645035a0ca4c42588b81c646c283ad07502a96226a5a8eac93cb0de44f2587b9d420964c3d8ea6b10b05543d0880f30f917b62a0949f0bda212440543a7874e62060de934e874f621407181bd037607040df8e9d1d3e3adc75583a71d523a8cc4088a10a9e621e2238eaeb10b12ecc428eb703964d3ac42c4b9095e3abcc41c4431d650e961d28ea6874f3aa40a2934f00d2038c1d3988181e603d475394451d6561fe2218eaeb0fb153c21543a7837e3aac16381c11d6e1d1c25d81bb1d3e02340d680e301961e3c3fa87f930fa1adc322824f27260ca41d38ea4b0fb038c36390631d4e1b2422c8eb2b0f7039407186d930f3196435f5877aeaa023c7525875852a0c423c4c111011a06b40718788b0e70ca4124587181ea45f2c37d0691c4961b62668438b0d7041475358698392059ac33c5b91d3d57f61659391049e611c750507b820a471a667c4a907aa119a4f0c44b1d5e333c75c986913c212ac9d249e188ae3ab483d8ea3199e3ae4bb995fd243a27844068e9d21c2432c194986703d608e412998699d52457c7535867a3763a82c32c64505a23a94034984d2236197c2158eaeb0c70b44752808f05963a9c16c8eb900d20acc07b84af0d921e3c8a987f90f561acc35b86830e8e3ac475b85bb1d3e4cbcc30c36702f900560da8069065650e440491270f8600541205439801e0044a1c55318d9254c2c2fce9d30bb0cfc7555615823a5852872d0e50101466e8cd85fcb0b7352425484ab095a3ac47578eb71d825d1abb6c15f1d3946a615a827f2eda46a48a358598a7e153ca3c537b836e06cc9bd58578c8a10aac2ac56b1d6d614e2228eb2b0a3081c13d584f86da54d2c26c08f057e) (q (ReplayFast.packedGroup 6 0x41c4757487d9d4601ac25c915330fe21f475947d98f5e1f0406185c71d4e0b2c751806b02363a7c1668eab05923a941b381f1023a0de41b1808d01821f648a990851d5e1924a088c7f1c4a01ec50d50858186171c75382cb1d4601ac1b1811b1d3e023406087af0fb2454c40bd87f30a51ebe08d8e9f0186171c75382cd1d560b24752836706c6042c2f5c7ab02f9171e2e38ea30066047408f8d491d520ce4126865d2edd171e2e3825727fe1ebc71245c7b0b60d8c08d8e9f011a171c75b84bb0bd6389435f87af88963aba35fd85b0c9250a49d38ea08bd70d8c035811b1d3e0234060880922361e3487083a50bd63abc324941120fa0064194842d0a7e05922f5c36302363a7c04680c122fa010cc4645c78b8e12bc25c88168b8f616cc20836300d6046c74f808d0182202406180e7006a171c9958eae8b8f15ac21c86450f090d8e06180e701a6046c74f811f023a030401a8029005a02ec0d981b11d6e3aac79989e126d60b5c75c8e251d4e3a8c12b836329ce3aba1b1cd490b8d030e08d8e9f023e047401a8d4906c6469c75780c303663adc2e3c56b20e210e2061c02d00520e941b180e9268e171c75c907b1d4e1b2425786bf01d617ac75580c31d46046c74f808d23de469c75787af1d62046c74f808d023a030432297470abe421421f844508963ad475b8ead1d66435471251a78b8e3ae435f802d00520e941b180e901863a8c06080eb19632784a738e248f5f171c75c84b5005a00a41d2836301d203ac2f58eab01863a8c035811b1d3e023408e80c1021632c475787af02b642141e08eb706ba06cc87894f68f5f32c475785c71d7212d423186bf005a00a41d2836301d203ac2f58eab01863a8c08d8e9f023e03040858035087219143d798071d6d32c62e38eb901863a8c32486bf005a00a41d2836301d203ac0618ea3018212c44f087531c491ebe035808d036641f4065832921ee626a35fc02d00520e941b180e90bd63aac0618ea30d7e3abc2258e2504ae3aa47538337078e53a235fc02d00520d8c2f58eab01863a8c2e38eb927fe4dac75345c786c6047c08e8d490caa1b121b1c5eb1d56030c751806b02363a7c046811d0182042c25391a719623a942e386bf1d5e0d8c9ff8ea71d520ddc91846bf8b8e030c75191a719623a940f884a70bd63aac035811b1d3e0234060810b099613142668eb71d623ae40d986830f1e1ebc40c835d1156526471282571d5248c475345c78236047c35f8eaf099613142e346bf81863a8c8d38cb11d4a129c035811b1d3e0234060810b0d7e0d8e75c84cf1d6e06cc06590f706c653da35fc1f1094e046c74f80c1282219243e4943f101e06cc35f8eb707ae4e962638eb0a34f17ac755987f1d66469c71280f31d4e13ac92a51a7b0fe4e92658c5eb1d56469c75483371961469e25380c31d4601ac08d8e9f011a030406590f7021600ccc4546bf894e109a2f5c11b1d3e04740858033070e17aca5390f70d7e133c8d38eb68d7f17ac08f811d1a92195401a85eb0f66046c74f808d018206c40618ea300d604740168029074a03a435f878d0fb60e1c08580330cd23a940f890ef070a09928d3d4f706ce469a35fc6bf1d6e12dc2598eaf1d6261b6a7d986c8d7f627475784ab1d661afc2588eb08d7f1afc27d9684b13b15acc3654a78bd61ecc08d8e9f0362030c751806b011a047c08e80c11a92032c8d88eb7294e12ac2548eaf1d6215ac3309746a94f17ac08d8e9f0362023406080c31d4601ac3d980cb005a00a41d284a7283b4d1c07451b1895a12dc40bd8531d5d1ece014802d074a03acc3f80e909863aca2f5c11b1d3e06c41c3811d021600a40168033074a3ae43d980eb30fe03a475984bf098212f47578eb71d621d1c2f588171152469e3348ea48bd761fc75984c11d6e02f487b884902f617ac0c785ff20f11f6608e811b097612e425a8eb71d5e3ac484297468f673ae408d8e9f03620e1c0618ea300d6023408e80c1021600cc3348ea503e20d9c3ec82690d063ac48d387b30195469e01a8029005a0e9425384af08de464c75947d982161f643d9d0f702f919a61b9827a81873b9406146638cc619a4382475786ba09ea13ac0330495030e0198248818303041598033049203040618eb9058e5072061c0c1056600cc8d840c1856600a40168033074a3a8c16282b7057a3ae47538ea5018209d488486c081833a8c15e8ea5056600cc13d82c51d72132475884cd1d5e0f5c2678eb70052469c75982bd1d4a0adc75382c31d56030c060810b006a0084016835d2c7e0db474f94f70f5a1ecc40c949b1d5a529c75081eb0eae010422b8e24a34f0b1475c83a50986469ac4dd4f706ba0f02c4cc1b919620cdc75558978c0212b442691990bd162567128601095a61fc21f8ead21ce46643b688430bd146660db81b303723a7474f91991d555e161d28160a1ab019c03a86010afa12b4c3f83a51a92202442c87711046439cbc2934f01320f8c2628d0f0a7e10e486a81650ca2008428f8c44a1ab019c300987f074a343c2a1856f82c23a722a9d8951a923b0475b8203040a154c75c82011d4a0b0404784af30fe10fc2258ead1c4a019c28b90c30ade3a749a781b721a9609e25784d31d62342cbc2868307aa609ac4ac03708725d1cc3684a709963ac475c8eb7312a3a8c1008ea50d06) (ReplayFast.packedGroup 6 0x10b4893832906563aac1e58105076e060c0ee442d82f23a7c019808f085a3a921b1d84130b6030c74e81b702a63abc2a781791d3e0304019825702fa192475c8363011e3a9416a842d831609ea1b1c0c31d3a03040db8ea902a63abc2a7810b165a449c9a7832906563aac1e4917882fb4a1cba2842c82f300b42f58ea702fa00a41d2985b0d7e03a40a98eaf02f20946255934682f305e475585eb1d4e05f41d2985b01863a740d7808d00d2030408591530f560944194987b0781094604682511d46030c74e81af0bd63a9cc2d83630c8a054c75780c10216449c83e854704ae624475a41798bd63a9c1288ea301863a7419581788bd717ac75c8029005a0e9416787b30f5e1afe2f58eb901863a740d7808d02a63abc03480c1094e1324267878f1d623adc407875686c717ac75c80c31d3a06bc04681531d5e01a40608ea730b61afc3c7880f06c613242678eb11d6e1d5e1eb854f08490d8e1d285eb1d723a9c0be802d00520d8a35fcea702fa17ac75c8029005a0e942538363a80603a20bcc17d30b600cc1b1908502f21d5c752436382a63abc014802d074a129c255941c82fb17ac75c82511d46030c74e81af0182042c16d82d51d563a941b3836302f917ae1288ea301863a740d7808d02a63abc060864909721e142f58ea730b61afc4f28e25065631fc75545eb8f0a054c75782511d46030c74e81af02160b241668ea51d560d9c19585eb11311e160a98eaf04a23a8c32480c31d3a042c014802d074a1e1450d80eb30fe616c13a80e91d663a9c19584c1097a3aac7548eb71d620f1c8fa88969437054c75784b904a23a8c32480c31d3a06bc046806901821e343c790e1101e279450d8ea727fe1afca088e250032001c216814d21f9286e0618e9d04a23a8c4f28ea906563aac3c2965e93cb054c75784b901863a740d780c1011a01a43c7880f0f1a43841288ea30c9209023c2c1531d5e12e41288ea30c92030c74e81af011a01a4060832904ea0de63c6878f21c2203c120d219048109d60a98eaf01863a740858029005a0e94075987f01d23acc26084bd1d6e49d4758425180661e14128985b29223a9a128c1770f0a0944019827505a20b5c7528eab06f2421213ac78504e909460a98eaf018600cc25c8eb905b20944191851f02491e16019878505ae56bc1244785818605dcb6d80330f0a61fcc2d8eb31d4e44dc165917506460f341a347859d56196475c89e502a63abc25c90851d4a1e140bcc1531d5e030c74e808d035e042c06091270a8e3ad42a78eb700d21e343fb91530f560e8c50d8178a10b054c75780c31d3a02340d7810b0182449c2a38eb50a9e3adc034878d0fee454c3d5922923ca286e0c783c323b127960a98eaf1d7212e40618e9d035e023403480c102160ca431d8ea730b65d548a98ea50f5661823c2c35d2a69171e25f8eb282a7112c71285c70c8a054c19480c31d3a0304014802d14363a8c1958eab1d521e1405d81b7035e052475b8e9f09960f2498c936b1d4a3a9c0f88257047643cc3b680848f0b030c74e815314363a8c754832b1d56112c71289e50b8e191419480c1074a31fc3c29071a6c63a9a3c2c44b1c4a27942e386450182616c12b91670f0931fe16682d31d4e3a94c2d8257287d286e32f85c693cb171c2228eb3114312bc43ec6571d71205e0618e9d005200b41d2922102123aac8d0832b1d451f0636386c9242e3ae23d8c04307e21eb62dd8eb08b8f054c19480c31d3a3aa42e38ea3065647ac755479f86da3a922e3c0330499054e0618e9d0182042c0a984a70996131425f8eb71d623acc0db809130fe449c2a184471d69054e061815320e61dcc2258e250f3e3a8c2e38ea70f620e9ec2d83a68b8f00cc1d285c705961eb23cfc44b1c4a054c83987730f3e438406086630f823a9c05e85c68f83030c223843f269e2282330c6610101198e12b987d0cc3001c11c415381863a7440b8eab0f8202ec06381b7035e171c75b8e9f1d4e278409081231c4a198c751825702a61984c29415381863a74085853f0aae4d3c0a946618b8e3a9c0608035074a352421c86450cc208fc75c87c90d9220a48cd466385ae198a3e0c0c31d3a042c3e0481781863a7408581b50f83053c4f08e250f63111c9a745c781863a7403480c1021600d43d882cb059a0b247518eab1d4a06d404785c7102e20223cec79d27e91ec6014802d074a1ebe08280e88cc7030c74e80331a9206dc0d78eb71d3e16e4090866304951eb64428eb90cce092a31dc2cb006661ca2e3d10b0f86055c8f993f486f30ca412643638f621fdc3ed87ad0f8607c4195826504720ba48f240c38182042c01a811b1d3e023406183630b8e3ae416782db05aa0b647538eab1d4a3a8cc2d836700d61ebc1bc8eaf313a3adcc368eb129ee12cc87843798186171c75c82d91d461f0416a8ea50042034c1678ea70fb2436419483a502ca030c2e38eb905b23a8c16a8ea503e2030401080d3059e3a9c3ec806b02363a7c16d8eab06ce616c08e837906c6023408f810b006635244f2817d0f6243dc3ed80cb04ca12dc13e8eb7044615b431d47d984ae61ba3e0c0c30b8e3ae408d8e9f05b63aac16a8ea506ce0d8c08585eb8bd61f023d7c5c71d72047c08e8d490ca9171e1b180c302363a7c046811f023a03046a485c71d4e0b2c3d787d910fa))) (q (ReplayFast.packedGroup 6 0x8ac75c92613081030e15b806d30fe129c00a83a526ca3ae426484cf1d623adc04883d701861e3442c880921c21db488d842530b21504194863b1d69030e00a83a5036e3a744f080c31c4a48ec406880f21c21ddc13a866084570b7c07383a52e0a241471242019d72132475884cf1d6e0f5c04881e900da61fc2538015074a08ac0fc82011d423a9415a827f0aa61e344048fab0fb6446c98e8425084e1a14c2c854d0a92153c44a8e9d06ca61722a9d37b036e06e4c2f43a7874e133425ac5530cc90e9e08283a527c905561d284cb02aa0b2c08293e482ab111c2658d491d4e12d421c853f0ad63b0474e934f074e1db43cb8154898761fc16b82d105b23aac7528eb9036a023cc474155849a092c19482d702aa06d475544b5b0fe00dc1e883db07c63ab475884a92726574c7528eb90d9260ba216c04101d6020412c986a884715f400a934f21b63aa21bcc257056e616c00a83a50ee21f0c0428663269e09d6194815e8483095c15b985b00ce19148b388a110b108fe756804304ae1f041f88eb104531ddc3b687970afa095c15b985b2e8e10fc29f8ead312e3adc2b58e9d03063aac3e0822922324dca114c1af0f623a7a0c1ce9d036a440a0bcc4b90576616c0bc8ea5011e060c75193ff29cd060e75a90f929823aac19c8e9d269e151c0da981a82f30aecc2d817927264ffc7514179a9ce457a0a9c16102be15542b095fa82135f9c75384c3074a27840838e250212095c751812385b219649f24109b0b61b5c261810902a63a943b681231d460b64c3c415393c238940408043089e3ab2091c01521e6440486c86450652477c74e832b24063aaa084c9e11c4a041c36b84c3074a025c16a8cb5238e01d474e8eaf08b23ad49a78547010a46b491d8eb1296219142409888818700541d2921a81831fec99783d7096a2014923842680f30424895401582a63abc0bc8e9f002a12dc25887ad1d6d005611f8229002a3ae421681831d6e09d403c81231d46054c75780c31d3a01a40608029005a2784b758e251d4e482c120880d101e43843bb866302920212120c1531d5e060c75b807902f23a7c91d87ac847f005475c81231d46060c75b8029005a2784b758e2504ae3a9a00ac2410452060c75b8029047e3a9c03c80c31d3a048c75182750182054c7578649002a3aac01689e126c20f2c0828e25098e5b2c18a937f04aa3ac4363880d1d42212c14a98930d65090611481831d6e054c75781231d4609d40608cb0847f054c75781231d46060c75b8229005200b44f091b51c4a4984759422980f2048c75181831d6e05e474f80c31d3a030408585bb1d620244114823f1d720b6c75581b5232908fe11481791d3e060c75b85bb1d6201e40918ea302a63abc0618e9d0182192400a84691d561a0c1698ea48453039c03c81831d6e030c74e810b017661fcc2d8eb31d4e205c16782c902ae3ae47528799102617aa03cc1231d46060c75b81531d5e01e4c3f985b04ea3acc75380e7102e0b3c1648eb91d4a19249fa90290bd501e60a98eaf01863a742a38eb50a7e048c75181831d6e00a40168079036a3aac4f0860d06c6389475c8229236a3acc9308ea726c20f2ca02422981ce4e1203cc1231d46054c75780791d5608a416682d305b63a9c7528eb9011e07c432493ff283508a611f80c31d3a048c75182291d52053419480791d56054c75785471d6a01a406083a510121dc4120837920e2095cc48437982463a8c0bc8e9f01863a7403480c1006650fc8838ea503d60db484b93191d424d6c13e83c321ae3a9a120c233010a6242114c1531d5e030c74e85471d6a14fc0c18eb706f20d8c75c407982a63abc0618e9d0a8e3ad40918ea300d20304085832b045210b44049153220a1dc43e18241084601e431dc661312101e60918ea301863a74034810b045a1d5403c98908483030c74e80c100d220243e1911b02463a8c0a982411d5d0de60918ea302a63abc0618e9d00d203043248379047f060c75b8179047e3a7a114c1831d6e05e474f8229047f02443d6422984523a9c06981231d46030c74e80690182008440487c3047e3ae416a8ea50fb2436211fc1531d5e030432493ff047d08a60918ea302a63abc0618e9d00d2030416782c91d723a94324808f04524fd2091c1831d6e048c1688ea505b23ae404780c105963a9cc2d80c31d3a01a416b8eab036a1e3c40c85eb82f23a7c0a98eaf0b7622a4758412382f23a7c0918035004200a401680331a920924125865318890d8e267938484eb00a401683a501d661fc07484c11d65060e01981831d460d8c16b987303063a8c1b182d701863a740db81531d5e153c0bc8e9f0182042c13a9127011e613c7524275806609d21b1c1831d4600cc75583630bd6616c75382cb04eb09d4322824a8bd73aac0a98eaf0216030c74e836322a2442c0c18ea3036e153c03480c1224e613475282d108590d8e0c18ea30c763a9cc2d832901863a740db81531d5e153c019824d30ca09220c1c0c31d3a060c19586bf1d55060e1b18ea702a63abc0c18eb90c9217ac0618e9d036e153c060810b04ea50e489346bf86c63a9c0a98eaf03063ae432485eb074a0ca49b18ea88bd7054c75780c31d3a042c16482cd1d4a3aac195879d22a1060e1b18ea701863a740db81531d5e153c0bc8e9f0182042c1d282cf0f66) (q (ReplayFast.packedGroup 6 0xb4475282d91d720acc091985b13c238941c58ea101823aa42228459089e3abc75a8ead20c605e2060c2d11d4a023c16b8eab05b23ae4159985b13c23894222844f1d5e3ab425c8043010245f43b681b90362030475b87ad1d3d0e2e04780670082096413f81ed01021db43ba87d30fce4c748a3829505ee0e2c3528858861b278471282591d4207e49944269b08a45f2100c0730246616c4f08e2500ce0e941008eb3221a3ac4048830d1d5e09a425883d704b204247508ea91d724e2487c881f06720aec3228eab1d3a06d488e430d8402614a134c2011d6601cc1d282691d6e130492b80e91d4a042435f4269896202441008eb30246616c4f08e2502123ae415d85530eb245f4322804127123a82100c12313c238946a482691d5e12ac10086450cb219743298eb905761b24140822304b23a84754881121f2207c19c86b71d560cc474e87470e0a06d475b875f0b6e3ac2111d85b13c238949c5803b0012010c02088831d5a3a84406863f03f21f9c111827d05f10a0636484ab13c23894c2d876d0eee20144148280840309a4757812305be278471283a527123a84020825927161dd43f39843049608049f24295856a1532134c65f096a197c1d284cd27c9048e7538123052a3acc1348ea30596197c1d34269852a3acc753812300ea0e943c28269095e12a475c8eb1059e02640744269861a1e141f88ea5057a023c4f08e251d520a54759987f1d4e048c03a85c700ce0e9440487c327ea0ca41348eb9059e1e6c07488f7078e5912134cea70b8e0fc475282bd052a3accc3f89e11c4a019c186808f10121f0c9fa83290f0a048c03a8015074a09a4758809901d20b34359ceab06565db2134cea70b8e0fc475282bd052a3accc3f89e11c4a019c186808f10121f0c9fa878d0fb61e3c3fc81f10d661a0c16686b904d20e64755430d8f0a0fc475281f11d523a9c09180750b8e0e940639881059a0f1c074879b062a0c3404c8eb90d8e09f475886830fb91e161f88ea503e20af44f08e251d520a54759987f1d4e048c2e3806701ce129c26584c5099a3adc7588eb90d6662640db8e9c8d671a0c047878f0f1a1fe43ed86b324de1b1c13e831087e3278471283f11d5209547508ea7079a1e121f8c2951d6661fc753812300ea171c1d28ea90f3a468c1f884a7099613142668ea11d6e3ac475c81eb0122504c16290e10f7a441a3cecea9052a3accc3f8ea7024601d42e389e11c4a019c1d28ea5011e0af488087c321c21ebc3ce80e9094e132c3c68eb70f7b62649fe8e9c8f3b3a9404c890f0f3a3ac23d7cea5011e61fc4f08e2500ce0b3c1668eb91d566204c47479d8cae1afe75c868312210fc614a8eb31d4e048c03a89e11c4a0e948d187af294613143638ead1d620a8e02183f0852b3a9c2228123aec6048c37182952e9a3a8a14aceaf0246113c75683d302123ae414a81230dc6278471283a51a92095418782a31d410a5625c96f12e3207c4750916b1d49048e14a8eaf0b8e278471283a51d6661fc255879d1d62463488d882702463a9404b91a323423a8c35f88170d8e1b642708eb926a20b143de94a304aa3a8235fc0711d3a278471287d90ebe0b0c35f47d9836a1afa091ceaf0b8e27847128eb30f3a3ac48c6880d21c2212c0918ea3057a4fd43ec875f0d6b0ca435a8e9c82473abc2e389e11c4a3acc3ce8eb1231a201c4098295074a048c4548eb890971e747588eaf1d660a541d2884b1d460b2c8e693e49097171c4f08e25231a201c88f81f1057a1d7c3cd8ea91d72620493782cd22d11e767578eb309562784712987f052a171c0338015074a02648d08ea30f3a5d8c40b8ea5062a1e6c75482cd1d723aacc40984d22361f0c21588990a7e2066194832b28f1205e1d293c523451f6625589e11c4a61fc0338ea9078e3aacc40832b309a1f0c9fa47af859261d23cec295074a02648d08ea31d663abc4f08e250db23ae416287bd04aa3a843ce830723ee42823cec6d91d723acc36f8d490e8a278471282c50f7a095475087851d4a57f42d78eb68f0b0b24a1742959d5e171c073879d0e861ebcbb1879b22ea0c5475c8eb30d8e0a54c118ea2852b09f425389e11c4a0b143de82551d420a5475295fd03e21e123dec9e11c4a61fca7347b3aeaa434415747afaec65b2a3cec0e71e6a1b7cc1d47858fba3adc34193a48d7f0f2c75545c78b8e3a8cbb1879b1d72192435f8eae8eaf180491b938a8d7f171c75197630f363ae416283a500ea1114223843f1d663ab435f91a30eae3a9475b808f0d091d5e1d2807523463a944f08e2500863accc3f85c71d461914257875701325d1c074856b059a4d3cc43916e8eaf3acc1d298270bfe079235fc4cb098a3adc75880910d0b10fc75684471d6a2784712919921a9085e12a81eb00824e2c10b87bd0ee9171e32282cb27224e4ca6485c71d661b8c8ba8311055e1a6434084592171171e32293931d4a0e943428eb905820b2c9f285c71d5e278471284a730fe57f475b84c71d620f5c34189e11c4a4e4475080410596092c0f494c900ce352456e98471d3a3aa4a4698672f051a1636c86ba8b8f0b2c1d385c6847b08f4332c04121c91986861824a8c77015483445ebb0aa3a722a4c03907b60f8c2a48eac8a9b09fc17c4549a46a3ac213ac0152f0908ae25591e881873abc75180c31d42) (ReplayFast.packedGroup 6 0x95cc354003818261ac06080eb13c2389403380091d3a3aac0da800f10121f0c42c876d00063a8c19586628007000c4f08e25029e010475081f90182034c124414f8006002474e8eab036a27847128067018203ac00788590eda034c40f814f1d41003e0018eab00123a7406080d3019e0054047809100223a94758800f1d4207ecb928ead02fa05e43b690f303e2207c75141f1865608e20bec0c101a62784712825704923a8a0bcc0c113c238941209346801f000c0048e9d1d5627847128259001e3a8c19588fa801f61dc001ceab0006003c751414f93c2389412c8123818203ac040400f801e023474f80911d62023c7528d4927263aa4329872b066216f4382400f80123a740da80c101d6034c4f08e2500ce2164404876d22360424002800f1d4e3ab412082591d42501c9c48eaf0c8a08aa084d3470181003e0048e9d036a278471280c101d6033c06680151a9200147538ea906620cec0078ea1008209648be400f83f24c9a002c1050181000e19480091d3a3aac0da80c101d62784712806700063ff492282571d423a9c0078859220a1db4002916e801f03040048e9d01d62784712808f001e3a940a794a320e63ab400cc77321cd000e19480091d3a3aac0da80c101d62784712934f268e0414753825700323ab421e8eaf02f2000c008924330f90066021824122fa1db400890f304710026060810504ea0024757856b1d6e157c75a89e11c4a3a9c0918ea304ae03040758379104e006475984ad0c02137c271843f26a21b247568eb11d72090432b82288033041c06040099d4e048c75182b713c2389412b82750a7e00243b6880521e605f4084823b003210a20bec2750a7e00243b688051d4e048c75182b713c2389412b90f3002a3acc2558425003208e419491de801300541d2815f13c2389475381231d46095c13a853f018203ac06780cd002a3524194872d00123adc2b2842d01023a8402182231e724c9c7564009856e27847128257018212dc9a3938b0cc6002492487c88187030407589e11c4a019c0be810901863aca091c015074a3b940af40c3a416000c9c540c181863abc0f880c10996466475b40c183e2080475980c31d5e01d40608ea30246278471283a505023a740da81af036e3aac74f8eb7266202547998ea51d721b2411f8167269e22c430691ae847f030c75789e11c4a048c0608ea304ae07c41408e9d036a3aac1d281af1d3e025403a81b71d6e3ccc75c82011d661b249988ea5047e0adcc2d82690eda1dd487987e722020be443f864504fa3a848668438850308fc13a426993c2389409180c11d46095cc2d8084847f030c757843504d23aac0f882011d66030c75789e11c4a048c0608ea304ae616c1408e9d036e3adc2ab8eb5269e021421f823e850309a4755853f04023acc0618eaf13c238942af856b1d6a3adc211989484d307c40618eaf036a06e42f541f184023acc0f880c31d5e01d409180c11d460adc4f08e2504ae616c00a83a504d23a941408ead008609048be876d012200448798eb10472131419493310d650a06061843f1d5d09a60f8812301823a8c15b89e11c4a616c033808f10122784712812301823a8c12b82011d661dc41208ead01863abc21e83788483010c9c54223802a0e940af83331d510806061944483e3030c757985304463adc09180c11d460adcc2d89e11c4a095c0f8820103063aac0618eaf00ea12bc2548eb91d62026479942238246030475182b730b62784712825703e208040c18eab01863abc03a83a5095a12ec2598eb31d723ac416d910c8403030c75782011d6e12b4c41420181863abc21e85571d5a620c4f08e250086031c0618eaf02460304751825709524e2c758876d04825d1a0f8c0c31d5e00541d281610ad646c475b4167865200541d281492ed9054e00a83a50a7e052c2b741098c920422061c0c31d66054c084c1091d71054e4f08e250246030475182b704ae616ca7340c38842048c0608ea3056e2784712825730b60e9493080c309563ae43a9864502a63a9404b82d501d201c474e8167117605e60338859101245f4905876d0f86001c042814d0471059e0da81671d55054e0608ea313c238940918257056e12acc2d87530c8a498475c84210186054cb138eaa82cf35240d781b71d3e3adc90b86d30b621d120a9c0c11d4607c404784ab13c2389409182b704ae616c0338015074a054c404920b0f8614fc40c823882a712ac4f08e250246030475182b704ae00541d281b51d3a054c11c87c921e61db4c3e800902c214fc9244153836a1ad2060c20105b23ae409180c11d661b2425782d11d4a023c16b8eab05660364039985b13c2389400a83a507163a840fc815302f23abc1118eb702aa191421a824702ce3a740da9862844727847128067002a06e4b6e88590076208c2a44179895e616c4f08e2502f21914a60826903f201cc4f08e25002a00ec02180391d5a101411241798d920a0411141538246080415982d11d4a0304759808f02f23abc186815282f32784712865f0d0a055475b41539d5a278471281231d52616c10082b305b23ae41688ea505ae3aac1c58ea101823acc25780e700ce10841e9846102a6530419c8e9d0986446c212853f0a9e4e1475b415393c238940338015074a352432286531106054c88d84c31d39030610082d71d56)))) (q (q (ReplayFast.packedGroup 6 0x1c3c39988a30eca2414368826b113230c2513c6770786241461a826b186225644ae8c290e2e1aa4a9b93ad06f61fe42ea8bc7070e565430b831f03a25f94825441b87620ebc20d4a25a97e2b7250dd2db09024a8a482c4d3120a2ff40a5c5d12535051e0a5814721d9279654283850e8a1a6c5a2490589a6241445449e1986a30c461486bb0d523cea488c6a9121f186cb5b4905942624445f6890f120914b609583850a4e14b45a2850707de1a6c2e084a502ee026c0cb490f8ba627845428385168a1a6c903890f186527862e981d917b60dec1c08bc72ad22d12488ca13186a16ac2cf8c33181618444878a8503b25c8c9d683f52ff63082487cc3502565592482c59f181523ee2d28bfc917716248e848b187ea507cace86328beb55642df426b986a19fc619826b10c2228c85b857d0be909ae33a8c290cf6308430d8add0cfe30cc27e94cb168a17d42be85a50b3e114c5fe8c0b07e22fb44da826a8beb13f42fa88a98b92185a44cc2f115b909ae61a85f50d26174c27b889917fa5424135849b07de4b3244cc70b245517d627e85f30bea226445886e512b2257485088a891631a7c33f8c330bba2da461a48a9a2124eb2450c3831509226634a93ad0d2a2d140ec83851509225e5a2837d070a2f1c0538a84912b094c0f5828d008e5e6a442c7290aed220e8a7815e90fb17ec72c484b8422308a20cc2eb0831206627e85ac902f33342c78a3e9023186cac2972928bd200e351915727b51fe676586ca8fbb1aa40be46678cce3aec75f47d9820a07923eac5770226550a3e8c6a92a3a5ca432647c7aeaa1f0612782d706e11ef62d392da8f630d1c1a482d70cc11ebeaaf885a8f5b186c1f8479f967616344f3479d911621acb5b4793895613823c2c04907f6200c05047698b2242da3acc5851f291d4e11082250d2a458236ac55b2d991b4e284871321811afe26796268d731b543a246b786f218bc84e93f68d6b1964b9a46b3870a0e0c5b646a5870a2d92342c18d038e16fa333c09b1d763d041468f5c8cbb2a0c5fd812b142102e607d80b88ca75a3c89193da8bd71a8cb5f40bd900e1dbc21280bd22dd171e1b387d48b7b043c3c945b5896611922b7d38b095640da2a9c05d00b206aa2a6d27724751526b8787692d6d130e34a890a896b015cae7447f81f610b602b80b4884730f462544198d525294a6544178e324bacaf2440589b21b2a1f8c3f50c650ef620c948a874f1cdc0b887a511490e9634d82b086f300d40128138867704ac53f433197fe04ac543427599aa09d42c7859119850c362da8cd085f30264263935e84eb335413a8cec850313c40f3427599aa1634665426983be04141e742519ed63c8c0b48e8a847f06ecbd64237846e2914518857f147908eeb74823b1dde05bc722423b82da05ac71c4237846e1f4451342378b162892114d0790bf9088e37d8703068d080615d917a83e30c1c1e741838e0e1c9c85c95d7068e0f3ca4995f72d9905f630d973082f3143c20b40c1863e03020b3c40b2f25055634c864282a71e54098414f87022df2091c11123f904261f7846324c5030e1be8bc081834acc9a58ed32cc502fe0e685fc810b1a6c05340158d364eaa008c7010df20d12007c4ad03722162004c2db26d1001e07e8059016e415489040058d36173425240038006030408297731d4d000e00480c101d627847128003000e3abc0088005268e612425684af001e3adc75c8ea30aae060c75497ed1d55001600a8ea713c2389412b8ea3002a3a9c00189e11c4a001423f40158006001c75780c101aa034c1d288851d72195c8b2401181820414001832900223a8c08484ad1d6e001c75780c700123a7406080eb13c23894753825730921f1c2ab934e8023001c7579853001f001c75789e11c4a12b42578eb71d72199c0aa400784a20302002c1f90182034c12594070cb262147574003800a3a8c0018ea9066a479a002c0031d520f244f08e25074a001c75081eb018203ac0698003001e00543b690f304720ca400887d3000a3a9c8d48ea50476002474e80bf263208dc0d78e9e8023001c75081eb001e00543b690f304723aa400180c101d62784712806702ce21641e48010802b001c75089e11c4a01040078122800f003c06080cf13c2389400a8085268e053c3b682411d5a001c3e487c3101e030c04780911d4a5f0c75840c393c238940608009268e0904756934f01d6019c4048153087a3abc904938a800f003c06080091d3a27847128085268e053c3b682411d5a001c9a7823902ce0534061843d1d5d001e4f08e25000e4e2a0a7c00313c238940048e9d010a3aa41e4800f018203ac03380151a9243cc008885902ce06bc11c90d91d3e07a4752936f212e067414e87448023023c04680111d4a3a7ca3d8238810b000c04283c91d5102160028ea7001e000c0048e9d0182034c4f08e25074a02fc0a781af036e3a7c75b9347010a1db487981791d5e498475c91b306520ef486c879e82f303040048e9d268e06dc75b81af1d3e003c00180d5019e03344f08e25002a35242dc81791d5a1ec4364887d0f8105e603083db007207a479c823b0ad219148fc4085818203ac4f080851c49053e007814f018102fe0048e9d018203ac4f08e25011e023405f8ea51d3e51ec3e3414f81d62784712806721f5003e06089e11c4a) (q (ReplayFast.packedGroup 6 0x2f6c1bd8bc72a6e30d438b885518165a0c0bc48558cee30a461a871704d6305c2ef81788e431a54926438987121c8241dd809014d06061358c170302302c5be8cb1186230d441d8c3304d6305c0c08c0b0bbe1c646658c7e907730d40c08c0b196230c41358c170bbe20ec5f684d9198520ee509883b176242e40c08c0b186a09ac60b85df199520ee0c08c0b107614246688bfc90770604605826b182e30d42ef909b1076214c3024623b0a20aa2296c61b0c4659da1d3c14d074d08563188680830309ac60b8181042a22bc619421584d6305c6588c31030214b45fe921f17da1364287870b0afa1c9485c867d0cee2ec456e8c2118521c7c1199713185214fc6188c350d7608543548fe30bba1114abf452d947a06065a2826b112e38e46198ced0a5a2a146588855186a42dc44e85171cb239f423685db0b824fc474e885d12b2257434d80b12dde06049e482b12a2a54d4106821d2f6e308430c86349d3b38e46198ced0a5a4abc5424b4595ba38e46198cb1186230a42968a8510aa176c61a86a92cde2d1434d87450e121a0271cc52d150a21542ed87071c71278638f970e90ab2fb442a8c33186a3a742ee89e102f13a765f68855186614b45428e7d0a2e5734abf485584d6305c6588c3109b214b45428737114a215c30185dd1d4514b661a8855186644c42964855996230c4ac0826b182e32c4618852d10aa1d948988c330e0e101474e8bec93c31c5c89a452d84d6305c509818f196230c430286090bba134c26c8bed0b9a487c5fe813d02562784619870f0e6222743da882d0a59278665886770b46278274fc5dd22651d8e0a68762996309ac60b88970d2a3a946058cb11d523a7c3028853113e515c4f98c329d3f09ac74f8c169d5309ac7528c0b182e2a1474f826b112e3aa40f88ea5181632c460b860510a6227ca2b8c33069e2ec45098f8309862ff2754cea5181632c41358c17070e4bb461a4ea584d6305c33f8c33115e3a92753c695060e1d4cb444ea584d6225c183867b18423a9433f8c330d2a19d461493e10c36227442e92fb0c6608341f782b101622fb4aff94cf17f93a9633d8c210cfe30cc13588970d2a0c1c60b89592a1219d46148add27c2186c44e88a3114a2174436885725f60834b9c82b104da3a9494c869f2d6e2ec4ad981bb20f24a12752c4d30c113a8e2388e7d2b9a4abc5e3851704d6305c26c957f18663a8c61487111d4a578461a8bb107321fe635487f89d4b55fc619857d2cfa30d2751d57f18661ca42b8857d0b362ff461a90b7113a57fc3388c209d43177c60583c32a6e0dec9578bc69d3f177c61a4e9d8b9a38e61359065112d3896119825e9a931c4cb844ced8bba335661a870f02f133462d492e0996309ac60b8b7d8b0e284a0bcc179186a332c5be8c3118fe32c46194b7d96fa05e2114c1c104511d8e1cc831b0ec5332e5098ccb0b5230cc1358c170b0e42348204ccd881626d444b4ccb84d614fc61a85ad19622df46184cb184d6305c50985871962330e301884f20865a1c89a4cb184d6305c26c8bed196209ac60b84d917da17349034cb184d61a6c44b4c7f84d6305c2c29457114a215c301826b182e13645f692e12e122ff25bec26b182e19fc6198b6d8b0a4234a2b441b8d3e2da20bcc179181619d420d961e8c0f16e42bb441b8cf6308420d8add185209ac60b8c35115e09ac60b948527c21a7c44e88a510ba215ca658b452532134c303441b8e5e30d45ed943d070e56541c6872d178e0c7c1b8939306b611f20bccc0b186a30c420d8c210cfa30ccb3d826b182e561435488b7290a1d942be858b17fa05e42028bec915f164450944d78b1a181220dcc0b1862085461488af17fa09ac60b8c35243e2fb426c84d704d6305c509859108352cb6122820a915f09ac60b8c35147a19dc4578c32947b09ac60b858d1425135e1358c17211e106e33b8c32842b09ac60b8c352b0a1aa44f2861b2b7e204445988b5116e135c42e886b0eca4bec319864d0d9a013490e81eb100e1ee4145821484d709ac618841b0bba22646198677185219f456e8c21186a286e38b89e58d52560cac2472186361c82482c5a70a6d226644c8c3491f74d3439948a18b4a5bca44cc41b0bba50f444c8bc7071a2f6c0ec95069133106c2ee943d070e22645ed959503ea228244cc1d908361774a1e838712b225745428385168a070444c83cf0be65bba44cca85070a2d14397841b12b225740e081db06ae4c1c13685f301d1106e56e8a3d184224141358c31186a22642be89e5186642dc44e8a1b17b65a5c5a288fb17da1a6c82681d9083523ee2be95ff11f5106e54289e51866284c51e8c2104d630c461a8905113215f485b88a30eca1b2c34f889d14362f6c4ac895d0e162ff409e95ff02562fb46b78d672a5a106c1ab4a3d965a28f45424b2d965a2d9634c8709143d2cb61358c3113ca30cc48288990afa2d14b4b8adc943709ac61889e51866241444c857d144927962d5889991322f6c4f28c33120a30d433e8c2121722ec41358c310cee30a456e86a90c361e7436549e591322f6c0ec8a85186a172430b8a3d1842286c4f24a45886a1ca4287857093cb1c3c5428a1317fa04f42c7812b216e35c486089e5113a1bac5f6885d07e128fe09590c0947b1c241c28b45144f1a6495b489984d630c461a8a271866) (ReplayFast.packedGroup 6 0x12ac212450b8bd2211c88d921d084a142c29448bd80ea01cc0378e75096e39ba44cc6992499106e03a8071269245cc2ee841a874b01cc037825904a639ca0f9c71103e50b9e350817883e71a8447d417381620e92096c0bb22dd04a646382e712620374067807100de00a400e893b0a4204fc11d8f5903ba44944b4807100de00740148521027e08ec306812900e201cc4928a2506f64acc494412980e201bc00e80290a4204fc128823b0b3e18442be807500e6019438a903f113a226c452882d0f4a22f44a08509029a35f47b48e451e9a3bbc0b981f3025a04a43a28381211624641e98699265a253c44c82551f2924ee17389691276037c06e80cf00e601c40f285a513720ca41df89751ede3db24bac0df01ba26e419483bf019e0774038806f03ca169411d8199126201d4039858913ba46ac37e92df12ea05b4742832b1cd52776038806f137e39e41c7816d1ec926e649280dd019e0774038806f03ca169411d8199031e01cc1a18a252e0633dc1c392e706ba55d4af183ef082227742c489b91375277603a807120323db47c689dd0a9e1cd44b749d180ea01cc0388a252589260e2c78589136525d6038837b1eca0e3c4cd492d8a66562a48ac91500ea01ccbad832b0a8e3f6248ac07112263d942a3900885cf01cc03882e7144a5c0cb068cf6922701d403980711ee523e6391873c85eb168c2d5854a85cf037c33f80cf062a19dc49880dd00e601c41df891305ea24c433b867f01be03741df891301c21b0c067831505ce260c47c86a912ea3fea173c9310cee19fc06f80dd077e244c07086c3019e0c541c782e6922701cc4c389d11396244c1c792fc85eb262c48a82f112590b9e03a807300de3fbc80690071d0a3f3c17882e705ea539a7b9d75b1ee544ae039806f13f5448627e86e48c431a84365452d8c4214b288ec2591ce5106e03a80730836570a88cc3ef25b5443e9908b408387499408d931b03864fb21b7c70506de5dd2546cb4d070a2a32838d0710d95442e095980ea20f11d4440510594da1d842e991dca2070254a9450758e82185a76ad0751dc203dc76a507581de03c47fa4789836e153c83a87888027606c009914a9d93022c0488ec8a1fb12e42154ccf8d06333a13ac72d0aee45cc38182749d5f1c4c75750fb895211d426f913b014543de2d285d10a7943b61e990ec84eb348cabb423784ea08da878c547211943b603684b92239439e2a08f688eb31c4c3ac50e58a3e147401c50dba05a1b247fb42818d360a0286cc5810b162c727f8cff10a8e3d82819c4ab095e12a481950d7808a06449a050d5895e1b242714313820a0f2c1894ebf9d7e15d2868c1c10c2d4306399889d10e623ec13f8688a16b1c449464d1d80b20892678cd0119e2177c68e50b182da51c278fcf1f1d0942ae0408e59007e000a4fec58113f9425e264846ea11b3a8c93d925aa10b025ca66507d811a462a655c54316f907160e2836b195541c62398686a08b40fc82295aaa0c7241c658505584222d2a5aec5170ae90cc61988a14953f0dfc1c28b5c8d4b1a9454f837d14e13446257953099d333a42c68d1095df10046144aed811e0ad44044ae995da2bbc2c58ae8a08324348d2923a90670fd441983f0a06f1284a47849aa0530de4a774ffd8a2a04e27f1c45d09493e6626c86d09ebb166c09e4f419f6e3fdc1298fd89de3091c1a64e3b9c7605b47784f35856e03dcbe3825728a50a261448c029dcb00d40128140824b056c0924ebf837a3afa765c22305ae28922e3c0f30b8d3b1e0d881af1ee93b0628792e69d7f5e440ee4ebb942e2a240958c009d735b4c5e64d0d862a0aa23d8c7010f613106686858d19c90b0e16182bf1f8930fe61f8c409d6f1bf437b870330a13ad634285c49d670e648974eb1873242c2757c7150e1e3182542c1b915093ab638c95e49d571c9cba84ea98b925642618c0331861139e31884e682ff18c40bf4ea58b4a4b823bfc1b10efd2436258890c999f11cc66749058ba22412751c4ab24393a8614b96489d3b03b4bb24e93860e5ce272cc03d2f2d38e625e92d699db1324a8a4cd582d65c32666c541293d332e2cd92c0803f00c400f4c218e5e3082661c6952d1132c62e592a288ff068c23f4c9f8a1e3e6263fc0ff2f99264e28b8992986b0c8cb0b4c3380ee42aa618c0211d25009e93c8744803f007c0134c298b9a5862610c70f193d305e190961c98171a4c8a243e587b60f9429d4bfd81f649fa5f6c0fb290d2f6e02e90b4978f04e409e805f25b52df60d7977c800f0a840034b4585065dfa542c2c722d928f6077910f013d289637d94ba942706e43a38ec692bb17442d3861692b3103424d489785ae093a135c3f50b165ec20c0c591130105e60bc8c3304d6305c0c08bdb186a33b4750817919aa30ca43dc179186609ac60b887b17fa162c4ac84d309b22fb439b889d112e30840bc8c3304d6305c43d8bfd0b16060496795a72a6d25660bc8c3304d6305c43d8bfd0b162562457d56b0e6d21ee509887b181605e4619826b182e164439b88a510ae604490f8bec90f705e4619826b182e16143898731114a215c43d981117d921ee0bc8c330e2609ac60b858510f622bc5424959830228945ed48af82f230cc39888a510ae09ac60b860904d6134c666487b8302549a42ac5dd10f505e633b8c290302))) (q (q (ReplayFast.packedGroup 6 0x55c015807100de0764a168ef5083650aa039c22f004e19fc039898302ad01ce01381290e7a1c8c06f80e10d8642e403988e311b63f7c97b88de845f0bd40134157804e08d42ee96ff0a9500ae013801d0056510a0a4c3d307f503762c483a680df04a4038806f079a08ea013c02711e5033eb9386ca80cb40647ec86492059009e013806501ba033c2e781de80cb019401385591382152a03dc2531a6101d6839807e80cb009cb83802700ca01ec0a4812912924abc2ee81872b6625e44c4807513150526013854a80f7009c2a5807b00ca009c4a489d50e2a26dcb41970880f725a4013894900ca01ec82d8591114a215c0ab81490a95055e725894882934abc032407b8e36238446997090bba4abcb854065804e25244b4806511a6238c03a85dd2e1601ec4668517050101d6387970880cb25a401389490b2201944db8769114a215c3028065004e26dc03d832f12f10196013894912d201d4038806512de1c3cb8485dd00f60f044bd407b825201d403980710bba152c4e8872d258a0f24a3b4065804e25244b485910e2a40fcb84889d1146226c452882d0f9e1fac42b860909a60cbc4cd831b045e01ec032814903724e7203dc07500de16b44df846107de055a032c53f118212b42ee807500e201942f78517109215ec065872900f603dc71289cc865f009c2ee807500e20cbc1cc89910783145c2ac857a865f009c4a485dd01be037419483c112d2164403a807300de433c34f832f13224b94a2e925d2b86265c1198f4f1e1a39b2197c027129225a42c890cf0d3e40fc44d87eb0bba037c06e832907821c54037831b065e3ddca138f1f0b5a4974972432d84661bb2117c31b045e0e54196428180ea01c42bd92af0e52233c45388da843f1a5c4ac402782520a0410f83070d2a5de445e850b004e51cc20d48bd825219ec067801d0baa174c05a8ea6843f172410f8280883701cc037841b117a38d41298e36917b095412c8f08843f22f4468801d005204e4015821f0cf61b7c9f38f37285a35843a248d1803a00a445e81390056087c33d93e7083650b42d292d0917b0764094428182520a040ec88e48a170074015927312f90a06140850b124921ee2c7812b1065142e463850b117a04a446888d5003a00a40c7813910f623741e6841a90f7063c9f485a50ba24ad487b896912c2253c4a083ef0e264d5443d48dd803a00a40c78139019e01cc03785c911ba02d434d87451a5209546b148dd825200a40c780dd00e601c446e818d063e0ea4bdc868091bb04a406f802b2b6609ec9d448d58e12289a468c01d0a1600ac9398a27044922f646388bd0a16063c015801d24e601c403780290272089411d869924a522f61408925225601cc094807107960d0a285c3851231106e039806f1e0238cc12b8f0286573c2471b82551e050a067bb80df019e01cc038806f0836167c463860d065626f40a68f4d1c8a095c12a8f611e8a0c44150845908a60a047618f6b1ece11e44d7432b8afa40fc44e882d0b4a167c09480df019e01cc038806f065605347a68e4504ae095422c84531ec23d140ec8f6b1ece0c4415082811d8611e445e432b914a1e9444e882d0bfe01d403889b311a22374476850b1ed20cac46a48ed829205c246ec12902560764476450b8bfe04a4014801d0a16247c79348d58252244c1e5942491a301d4039807100de3d347e98e6b1fb605240b4850b896e142a20dc9a91306237c468934911c61774acc841b11b5234646a812900e601bc0ec89b912761c2c2e889ab11b22344a1089fa91a3237c38a812901be033c03882df06220f2c3a289370d360a9448a88dd11a23b0c23c9354937304a4039807100de59047b683cb122926ae014801d02724aea4d4c8e1130704a400e807100de08ec01488ea92eb16ac85c493b930623542c088d2923f076409d4903920626cc48f8978926301cca248f14923f04a40398071005200740a68f57289223ae0ec813882af160c8454129825244f40ab48bd935226ac88588ea874b172c965415792ea055a177d6c11e39055e0ab88f30252037c06e806f05de608473183a5296e3a0a177c2ef11e604a406f80dd04ae095449d93a1296d0bbe0ab88f301be03740398dbd1f3e52541d28fcc82af231c47980df01ba25d44dc9279292a055c49d825704b2394a0abc0df11e603744ba89b924f25254039807100de055c72182e39c82094c71f415781be23cc06e8975137249e4a4a80cf03ba068c0cc818f1eb2231c498807500e601bc03281571cd239bc7278e291ca60bbc171808d035e473c3bc8859095622f43078e7082af037c47980dd12ea26e493c9495019e07740cc818f025201d4037891f04a63a04728854702ae0ca4119832b06b239fc33b8ef31375055e08881af23f6055a4e5c7ab02f5247e06f88f301ba25d44dc9279292a04a406781dd03323d64498807500de397472b8e4d0a8e0bc417782e305d202340d78111123e0d641949127096e12ac732860f1cc1247e03780751cba19fc33b955d123e272cb8a86491ccd26e646388f301be0374038806f28922774c1094951372094ca2849dd82de05b412a8ee6937301c4037944c92eb00ac00e8225025219f41ad493b918e23cc039893b02da3eb412a8fcc927701cc0388f43125309547a546679c563b3c0b68666908f43cc3b6987c8a53) (ReplayFast.packedGroup 6 0x95ca5e4949ac8a252248fd645123d44de0a69137181944eeb9b8982a26f2f94c088c04a26b0dec5015131ad6244ae0bf8c50a24f0bd4a3192629543309c5d68c23208a2f5a54fd35702f12a665f78bcf174a41145f94a69953e2a641be8a6894cb0dfc53249eb87020dec4f546b38d662a82892c6952ef1443602f841ea18f0eec4dc88a2957b08347ca4a558d464bfa528ca51157a29525c2c5a5199222ea5afc0a71e892aae555838517092a6e8638a9b070a2d7a863c37d218d44260538f7690ab306442a860495634c7c5ee4aadaada2f5a315caad156210c63518eac87db18ac21884010a3a0fb251dc59f147541163519044a20705e45ec9669185d288651088bb194d4366a8b8178862f0a8418b4f6fa4be264c2374cc982c65cdc28a94a8948b166c5224a3b8a2e17c4aef49fd93fa33242c78a3a94c73dbc86c8a62a1cb173434d84a5093602bc054846b21c943ae56b858b15a54396472894894f727c41c28a7b0b1629fa86cc37d14e942a6606858914292a561c18a94a14317447c6508ba35a5d9a842c59b257d416e15b91c4a0971c2c34a8a1f136540f6bce83a4a0530e3c5654c4f8312313c2e187031da5313e0c485c48abb1574627501f86fa2f0a66eccdd0b1e292a537d01f14de0dfc5b0501f870a0df454e501999ba162c6844c5998ca162c62c4c7394a60e1455d4a4198e62902808c5d91f19403e0538c509fbf5ad45e64f9d97420df45994f8d8e5210d42cd850f0faa25b243ec87d0a2e331caf74519806a1464aa14c5b98d2162c62d4f7797860df45a04c5198a25b7c59b4a138976284a7b9c58f15493dbe1c2837f16693d661c28a52998b33141554f4f81f60ab273fd6330d1632d62ee8cb4936f26dc73f92d09e971a6c7bc4f45968e3cde1be8bc892d31c2c4b440ff81fe16ca4dbc18b0ba214447be85c50be626da799c70f0e953c9e5aa837d18853c7e5a38385150d29461bf837d14a13c3608997bc9db34e4c76c4d238072189c6914f09863e4c5a669cb4306fa0e145e280a71505290e5218cd30b2228ba781c1192b153bce07180d106213bbe07384389db33b641254edf86e239d2588c0d301ce1412281d0d9162113be28184ef247d3b765e9837b177d3b6616582aa9d87034c05a4ec1ad0a241a662c5b3055928fe27d84e901d128de51f8a3719892906520858b14513a9e20188e2992b2f1c9684b9397260df464a46618446198243ec51710f939fe6a481389cf33ad408a85c48bf7145c2fd95869ceb2b341be8aba9ce30344b544e6dab6606249f64e69a236613255ec3851579399638585110e09395e276850101d12c4e2df87410e092c4658885851625394e1d983b501d1392e2fe81c70b8938de1558d1d055938ae18490ea9c4b056c09c4d49af4614da67bccf7141216245fa4cf78b02163c5054817902e16042c48a32996b118c6584c4586fa324a61ac1db01d12f6e2ef8d4884eb056c13a4b4f8be2578251fc5890b0228a2512c31f06e65b341a649e5826a00e24eec38317ad275661a965c87630ec407449d1a1b6409a4e6c58f147d27261f789c18b323b024dfd75f1ed926f62f88b5c9377173c97249b98d460a024dbd0292d09096e12d94ca86170c2c85449b38e42029a4d7c2632d7d26ae42d88712d7d25a6287896893531d0c158499baf322f1a4cbc1bd02c9264e06a80e503b926464c8899308ea11cc76e4993a01e11e476f49919dc2407c23b901093170aac157898981fa0c524c3cf392ac5260e934963a803b0074842497d803a440a13ac01d04e925ee00e90e492f300745ed42f9803a0be24b7c01d23a525a600e938c92c300748864959803a4c9a4aac01d2e4901e600e807880130074004494f803a4fba4a4c01d3005250600e8c4492770074c004627803a189a49bc01d2af124c600e972a924b007465a491f803a598248cc01d276d245600e96ee92270074b904903803a5baa479c01d132523b600e8ed891d70074b6c48e5803a2d3a471c01d2b81238600e935291bf0074af948dd803a464a46dc01d2c7d236600e964691a70074a764415803a1052468c01d27b1233e00e91a2919b00749b048c7803a4cc2461c01d26d5230600e9108917b00749424863803a4a7a424c01d23691e0600e8f328ed300748db46ed803a4282074c01d01d11ba600e904a8073007401c45ef803a40f22acc87310d1152e83284e68a175024365441b866e5cca1e0d2590b850e9e34d9206865f0fd413586e70dd2218c319431babfe4aa217ac69b01620aba140c7652f661b32132d4fd269508d6381934a845f0fd40be41578b9627d2094d6810809038600e94e1256609bc87240df8d26079a039c1bb03320772038c3352ea901be23f81a3027204f408c87ee808f011c14381ed013e1e04132402b87965d2a014c11302c1009eb0a8160803b23cc00e80270cee255200ec01d0056009c0ab85a12692177409493b5069e1914119898b0cfe19f438b898713ca272200ec02b00de0074094802700523e7409f81570b4251cc498406f804e055c2d093490bba04a49da834f119a230c47186770cfe19f438d88db11be279446c402b918e055c094801d005223ac015822f25a100ae11780730252009c1a781570052007409f802b289201bc2c18677120501bea23802680570074094802700e600a409f822f069e)) (q (ReplayFast.packedGroup 6 0x3741aa837b128a163c5108bbd25de33da510c5910b1e2fda4a2c0dd0b1215f42ec8a2115321764c06894508224aec98581370dfe24c410d815495336034b264a218bb203742c487150e66227442e857d15322e845108b81138242841f793db184e55ec72d8bc2974303742ec8a990b121c54399889b20862274439885d0afa2e044e08c9f21420fbc201801f27b6236c6139317183d2e0638a8c0722324d5254cc5910e2a1ccc44e885d0afa5934287853507de4f6c609435586aa2812510c70b0fd90d5606e858f17a22b3c06e85910b121cbc1aa87150e16176454c8733114621b45b587ed301a19c451096b919492daec068ca295331c545ea89c997ae2f4c4e4935481bb03740bc44078d2e101c61440dd95320374550d65917452a6654c8aa101ba45d2550caa1153203745b54aa18cf62a6406e8aa116d72b2c5d982f127362eda550c0dd15422eb439b889d10e6217430e892327b62e9c10683ef2bfe457a550c0dd15321a54bbc8bab176e1c3c1bd8ba11d3e418a54cc0dd174528862e885a5301a33245104a778702279a334c2e917010ffe1758b6a87f71a6464e40dd8e2a1cc41fd866901ba228c43696b91136410c338910281bb0ffc1fd80dd0e2a1cc444d90430ce24362334c3ff01ba2b7c8228ae287ff03741fd8bdd0e2a1cc4451886d159e5ae43388bd887f70ffca9e83ff0d4e0ffc06e83fb2aa64114aa643fb9ece1c54398889d07fe0fec416872f06b229dc885813d17a22f4c095859f1e490ffe06e8aa10e2a1cc444e885d124e3b7406e88730cd208447b383ff208a44ac8b4871501ba300c18d8a9887ff1cc444e8873168e0ffc5ff4f678e2a1cc41fd8b85913a21749ed83ef0fbd19a61fd872f06b2278c5c2866922ca44aa334c7150cd12e1638a8731113a21749ed83ef13822e1456a4edd97ae28141fd87150e62227442e93db07de249c106861d0baa21cc3978359232a449c5e795ff17a258bc5c28bd290ab0abcadb82b08d4f3b7450243fb83c203747d383fb0e2a1cc444e887313c6403c50a8a0f141a45a4a5f84d9140d0fee8ab8fa70e5e037438a8359201e0fec3539045297e2a84398889d10e645a489a84d917e51a9e38a8731113a21cc5ff8c2307ff0c6c8b48bee87f70e041bd87150e62229442b88a30eca21b444e887310ba14842ec916b2276215417894bf2d721b3426986a7226644dc7b68453088e117c7b38f691c8a010c11583d3100e447c3ff83fb07fe11cc493820f228e4a2242ac8551561455e06e87150e62229442b889d10e6455a8b2c7150e622274439916915b1455e8078ad715be2b648b4981115a13e9e06e91570e2a1cc444e885d232a21cc7d38bd722d246627d3cfa717ad455e5ea872f0d0240448c55133881626d2898c38314a5437ea6497350dc9416e09b81350c4d037633d80dca097095c82d4b5b84ae3fba2a8c9b511da00521c4c21116b5037606e953d01ba45e41c495dd141e2fe438a8731113620dc3f58551180e412c8d08c12a0971c5439888a510ae412c26b4551941e455c284814d0aa2177448394e4871303748bc87150e62226c8218389184e53cc825d6832ad90e2606e91790e2a1cc444d87eb180e455c825913081bb45e406e838921be1c540f083832a720c6c53c859f2a1648aa86fc7150e62227442e93db07de27040f04389a26245e41c480dd23421c54398889d10e645a41bd90df226644d65fb831b17cd44ce38a96832265437e5de831b177519a6569831b15a10e2606e87150e62227442e93db07de533a06ec7150e62227442e892722f20e2406e86690706525a334c7150e62227442e8927041a0e0c3348a7d029a2762334c72f06b207841c195390cd20c6c9158a7881bb1c54398889d10ba4f6c1f780dd1dbb0e0c4ec40ddafc6037409383a4871345e438a873111361fac44e91a31dba3e9c86f817f0711437e39888a30e5e1a548cd88190fda0c2486f96fa8cd31a546be83090cd20aaa7d3c7150e62227476e88730e5e16b47d38a09063644ac8b48a069dbb3b745fa4fa78e5e0d648b24389a26a0e2459a8fa71599468e390912aa21729dc502910b17a146862cf919baa161fb28ccd3db07de1c54a678bd5179e09ac5e8519597ae249c8c9cacf04222cda8bcc67522f1462e5e98be116db177c5b6517997b21c5439888a310da187c56795c52d6d45d61c18a728e9f1a8c9cd95572c661d3c365517387a615ba86cd0d92b5630e28b6c6a1080945ae38a8731113a21742ec962f07de4f6c550466982c6059498d9733023a00cc0718668a2d33e5430e917722cf08341f791269dbb21cc7ca861d22ee57fc10683ef17ca449c0bf8edca2cb265c45d515fa24e2e928abca0f07122f0a06dc0e701b5453e076914ea01f403ca6f430b8d260c2a070d3bb01c10cbe2c5832e8a97176c2a550d781e2435a86ac0f721a92d160768b449e0714bc78140df89ee037a8a8c5cf258d0c4e1668312986300d46184ec9811a3b22298c1a50a6204f20a3c069028d1c7e036920a83070d3c0c145498e3e1522688c06726590fa601a83e887170ad41c5475781ea1d5a489c2bb1a21036e06d8912a29f01249064845836621122dec16f0b79198e15b86628bdb12dc2f6423d84aa08f243fc2b510fd24eeb22893aa29703ecbd45145898e5e32162c2c529cd07de15f81f6a27b) (ReplayFast.packedGroup 6 0x33e33d80cf17663cac0678bff019e3dbc3848a271e3d3dbe067817915be30642c5903f11eb228c43686711edd033e06788f514e623547b948f5819e3cac5d380cf17562e942c588f50e6d3e7e39786a31ef30d5cb7c40cf82f21c543998f79019e3e7c43388a30eca19c480ccc1517d63f36b398c2e9f4f19c45f548f5914a215c47a4f9f914a215c56b8ad111eb162cc0840cf81ba05e4067886711ea19c454148f5870a19c43848a271685033e38a87331136410c4518765078623c447a8a53070a2b8c971968f2d2a1a8c1cf83a1019d3de6795817915a6219c3388bfa9ee70e1459949d98b1e280c1bf89d89ecf0dfc5664f2b88223cac796c57d25b53cae20886710cf62284384872f1e56055437f86f92e263d9c79682df1ee62ecc5d781f302f13dce39b88a30eca21b40bc8f691ede219c7cc8bea9edf30ac4f78c389ed330644338c149ecf19ec33888a10e6e2b5c45187651ec32b4456f817922da2b6a795cf2b2bd22cca795c6710cf622847958c729e5b3cb41ab8f409e5b117c7574f2b82f23c7c4338cd29d5f0d5c4fd4e819cde163caf84e6f93ce0e144ec4a7f94fe0e1459f4b71870a05e4b978b4296b3071c0744a478b16291a121d3930486262a54dce63085a034c13d4a6f90ce2d62534d3932c8529969ae83c706e121ee43d858f0dce0c6a528c5c90b811a962c3962087132a6c3528a6914ca29441c48a6e8d4b3abc40b86a514d2294453788610636532c5b84389a7c61a3c45383f5071134364fd845f08ae4b6a592c0d12d452bfe46e84a481b3025c04980cd01b23432018c02f006218ba57ec4f308c12bee8de90830559015602a906a95f33e6c73782531d0126ae4d5892695ef3ce49284af58aa659d2546d7551ead207657a8af715f62be4445858b10390c5e02c831693b7276c2c88f7294cb2a341be8a648ab34f2c2ac96b890cf5e7c43396b895eb2bfc57c8afd15f645b457a4b218a1215fc96945038a062c94590857f163139e617588fa825304a4c08487d8e5210d443e41439cf211bcb4280e50286170272dc3ef261512d621684b501aa396a564cac906e53b76ada92670b81188631090c9251d193630d864c8d4f1a9c24d45e3ae76178ca424e9f8d2613cc205972c9ccf0fd4acf83f099cf1a7c9eb43bf86e2605c1df49e993fa27a2671c16f1d0925ee9dd897b0b81336e07395bc99b34bcc31a4c87a80a4e1263ecce319b6336261ec0d301aa1b0a211cc8708460e6461e8c7c99c7339cab38ce29cc75ff41554e5b887211825cbcb97070a2ad25cdcb9b070a2ada674c5dd2b31310658884608ff31c5c3fc4a478b1e291a527d6370b8129366748a4e929b310452646a5914625343524e238dfa1c0c2bdc575088e15ea685cd0b1c463cb2719ce3304a638d2162c25505892b26b668342958f3f640b68f4c95832b1c5608abf2c4a2b2272ace5528aa398c12b8fac9cab3f3488e8f9e85df395412b82ee9cab3c540b48f56994b417c8cb4c9d856e3272651cf971da20a1c7e24c9d81e6095c03ec2fd22e201f2632c0d32a49318e0ef80e30621317672f8e670d063952626d3cd124d312e01f803d0005312634b8f789853041c2824ba18bbe286a5c0cf711ed61b247b0479d8f3a10125b5c5d10b56143c4b687252c5610fc3ea4a9589fa434494e4a938c4e237c9ef496f90ba21cc9ed969328f9053e288814f07ba17124a0d32512de2502548c7110e1e4062547c173279226d400a81fb198e25523abc4ad0ead29de2e7818713e929ae2c0831a93f3025c04982ae93ef18749aa9167124d27be30f86b12d6d275e34c890a8faf172cc0642c1a52251f494482c10fad272607a916e8d4f5d1c23043558732555a0a7c5111e563df206ec17901ba053c50040dd829e03742c783550d4e31241c18a8e8d4f0d5406e85910b12053c35389ef139227ac4eb49ef989631344f5c5d130191a9e1aa80dd0b2216240a786a71392275c4e083ef2142596c9aa8a9493af0e0c54949c98b120e0c54846a7989631344e0921f08063dba1aac0dd0b1e0d540a78ba686ab03740a785890bb20d54c068ba886ab03742ec814f0b1216441aa86a713820fbc5d697a5176d1a9e2c48ba886ab318c62e8f8d2c5e4d9c632414f86aa27240a786a713ad053e4e483550e2a275c399889b2086053c1c089ff2b561ac433889f8829f0d544e489d70e2a1ccc44e885d029e0e044fb861d07e227bc27389ea93af28144e4c0dd0b1e053e0a783552cc9053e0a783550d6729dc50246a787060e044eb414f86aa03742c485910d4e1acc0a785d1301a03741aa85890d660e0459e414f829e1044a678383070229aa359c6a701ba16442c4835518522dac2ec86b28d4f1c5435387331136410c44e885d13922e044e083ef27b6309c85095ab0d62307a5c0c0dd0afa16245c049c986aa403a353c0dd0b2216241aa8bd50e2a1ccc44e885d17a627041f793db2d610d564e483550d4d27261aa80dd0b1e54e45d080dd0b120d5438a85d113921ccc451886d193a6034338867b15aa3024b5c8c0c993b1c54399889d10ba5f8c4e083ef27b654f24e4cba101ba16244e48c298ba260345e949c9974203742c4871513912e8606e859106aa54824a2c38314fd0d5638a83550e66226c821894514320e3cad592e30d62285433a8a10953328242c58a0c928b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33e067818983b231ca067c01102b206240ec910f0afa0eec44e9119019d06260ac81890e5e0d5c20a8211048510562d28fb6848700440ac81d90312090c397835707762274b2d80cf1cde556c1f78f9513825e1cb9b85a5078f22ec59e42438776227406783ef21ed062600881d9221d056600881590312090c1dac0a71ce90ece1ab83ce871336f46ef82531b4d090e0ac80110312029c7958f9c831329ecb2d8731113a21740c4910f2be20fd4a75949725f62a8a0f9c24f05ae0f3a0acc1d90e5e0044340872f002207cc67b81590c1a1724397801103e60d5c27e81d302b2076c1c4844704850e2639783888487090c1d989070b7e134437a909e87671bb447283ce82b304f43978357002202e47db8ee302b23c92121c0950132170a10bc023049907ce052868083131cc444e80cf221d05660ca9496819f217426e8639292e0e145a140a589fa1724bfa40118ce200441fd818880230044052900e802306242ea80a5019e1cbc008841125766034985835b0df61bfc381922302aa42540ac86bd04463b2ca35415983320dda008c18916ca0294628867b002215f40c480a5019e1cbc00f81f30e5a17541ad8d07076a05620f9ca1d13fa24841d6967f102d05661d986e90c2e17dc43140118cf6029406787090e5e20743d88699042e055438086f90c52090c1ad8415078e0044b2e815903e5085e3d880a50e5e19ec067869904fa18c42298457089e0d6c7db8e8d204e085c7ec824384863b623d8c7b1103b06242ea80a5019e1c24484881c914303c487d481d863e57d439b889b2086227443993ad262e58223d8c0a518a11d9e1bd8bce8bfb015c54d418983120294aa64189819e02940c4446f8b96062c0a7441586b611ba0c4c18907750f1e76c872d08de00440e481f3acce45241554189913a226c43990432a6e5534a818f092b35029633880a503e622640f98411014a533c3ef964d03e619ec05284110fbe06220f9c1f307f602920f9c0a503b2029c33d88f50313029c62c40a58ce2062420880cf014a0ea41d78709082a0f1c0f98699060a0554b9f86ff0e021be431498512dce398c21680211996597220ac1890822033c05283a90bfa298a0c4c0a5079606243b3867b082a3a022fec69920b60aaa237c6ff0f6107ce0678a930149062606780a50cf60ea439b889d10e6298c34c82b1055629b413096672a6a18a45548e552a5e5424b2b8ada814b02942088671019e07cc23781890bfa298a237c0a513ae0294208867b0ece07cc0678ef32c7a298c18f8a6525b600dc2cd846e83e702943388767019e20740f988d4903b029420887670e12298c34c82ab02aa1bfc37c830d98ca61420f9c4110ce20c7cad98a6925b6166cb66834d0df61be432187430a7641e40dd837908dd062634c903f02a902963388767014a0c3439789db019e19ec521818911aa0dfca84881d222e2f320c4c7670afa033c740841505be06240f9441595221ccc44e88730d32290c18682ab04c2595c0bc40a58ce21d9c067867b0e6e228c3b28179014a0b7c20a88a111ab0c7c983939308fa189e3968ac8882b0b7c3b3873711461d940bc80cf144e04f44509225260e56cc13781891d422aa40c58627082a117c03141898d321c2418f9225260e56cc534826f0e8a062c0c485b1082a245432186f91cda10ccaf040a5879e033c3b3867b144e1a641559393272e0ac439788d50b5a1cb45548701069a056c0ae8627014a077a513c737113a21cc53193071e3e556c130965719a523563b3867b0e6e228c3b288d50d320ac41558a6d272639547b08ad691ab1d9c0678a63063e56cc5348c73047e3952450d51f2a5e3e64366939b19811d9e3b3857d2de622820f9d5092a5e5a540f98cdc91432354740876791421c2451387669553114c0aa47678ece033c33d8a63244a4c1c164963d1de630d23b3c709144e19ec78e859f019e1c247b98c211e3e57c4aad8a631cde1cdc983889d1146098485a882d10e61d9432e90a50ece2aa45b88cbc9e3b1c245138f1ca0b7055431496669e3b033c549867b0ce2033c1948a63079e1cdc18f930714d202e445282610f4a04f478f955b1cde42d432e80031e3a3c1c78a817501de08f2549c3a914c5107620e8409152541162e895b30a2252a46a495b898b33f7cb4d8c588bfb0c7c1d48d070bfa1be49ef45fd863e0ea49839095159111be2fe846f196140feb9f80109f9b06f41a14fa7b00a5cf42e04f738c4a3dcc5314b2d86422cb27b9c72b063e0ea498395b3212a4f740e1c1c32f713be62fe96d5099e1b9262cc0a71f4e2d7a5d8c3a92ccd23d6186871114861cbc5ba8e751fbe1aa473c40cf819e23d444c8fcc95d3512cb3948f591ea3dcc33d8bb117661cbc77c8c5b0ce2316488b8ae89df32e9477c8baa9f9b23d40678f73014e3e727d3c179018640fc8b68cd291eb19ec47a80dd02f22b8c7cf8ade9edf113cad24f698bb2055482d946891eb05e433d8fa70e2a19ec0678f6f0e66228c3b28b6502f223d443386711f9a3da247ac71511ea1cca7d3cbef10ce3e9a7b7c67b019e1c547b980a702f23dbc39988a316be3f7c3b297ff2ce62cfa7b9cf73019d40fe59c837d17753dce0ec80dc9edf2ce45f797ff17e53cae0bc8c7511463f7c669886d13dd030e0618b3e9df3544c5db87311df259ca757ca6d1d5d) (q (ReplayFast.packedGroup 6 0x4fea160c46305810fde2fe885487131ed40679503063e23541c1953710f629f4389888507120fdc4a248d58f6a033ca81831f10f62f4c38988852a6e0e245ea83f78b0a45dc39883f72a9a226c821889d10e616142ef912f211e50241c3931325110e2644295392a0616941c448858e2629aa43dc0cf03c2033ca9b954d0e1e4d541f783f5138254e240ec57d257d1ed606780dc8f63227445188730eca41c2390c581163518e6ac2854128bd18de59e838514f918b62e7897a829f172c0a744c384ae130a304c62d1659178e1638a128a172d7c78f402b859a00aa037c05700dd130e25594bc871703cc1c5400790de001a1e3c5cb13364b421c4c5110b9626da1afc5ad1bdd090e09392d082b3350c6ef82591b4d033e0ac80cf0022309c5f9824306be30741978c031432164439b88a510ae1c84c088c3886bf0764121c1590022309c5f980cf0486307450c85910e6e228c45288573022182461c84d302f21a5418392990d3e5bea121c15917e62a2c008817902ee309c5458a1910f6300c1e38a190e5e544c5db835726aa0fbc4e08c1121ee1694b9b88ba82ef0dfc5e6415982b2033c13e83bb113a228c42e88730eca05dc1c484c302f24f6c493804d048614841af8bef0d46142ca3e435f8776227442e93db07de21cc30e88a30eca0c6c60c94cf16da3032121c3bb113a2174493889b2086228c3b288730e1e090c568893517ce2fbc10786ad0ed617ac35192e32d2a06e4365835f2de9130e067815903b205da1c4c0cf02b20eec44e885d11461a54183817927b6130c1c441778776229442b889b2086228c3b2889d10e62174387827d02ee178c0bc8927098618e4568893514f22f9c5f7820f06fe1dac2f596950d5a18da31cc85d02f24f6c1f7861d10e60c6c60c85cb2c5e28543528c0c8bef2f141bf8a828bc705dc1dd88a510ae228c3b2889d10e6217413e817927b6249c2fb824317de2b4449a8a7917c62f9c3b585eb2d2a0dfc107858b0bc618de2f282f31f5517de2fb817884875fdc121967317ed17de34a830707135bec35886750829090e60c832f17fd05de0bb824302f10c6e351907084872e141dd417784860eec44e887310ba17dc0bb930704c205e42f5838882ef05dc387951913b20c6a2fbc2430776227442e81791f3e0e265f797f717fd090e18386950776228c0bc96fb0d3e44820bbca7906fe2eea0acc0cf00220eec451876502b22fa40bb824303b20e22121c17700222fa41dd88a30eca2a0412183898c72304a121c70b0776226c821889d10e617440bc837f17864c1ca1d82611cfe308a0bbc01117d20eec4518765113a21cc0bb97c10486304c52085f715b21a541838e9304c23e4c0bc95350712116433a9299183e1a7c31b424383b205de0088a810776227443987b502ee0dfc5e1417795022fe4387930704c205e40bb8c232f421bac4e68a0e82ef56cc0bb8cc301364fac0cb415980222fa412180cf0022304c0ac80110776228c3b28639898617da0acc0110486304c06783bb114a215c45187651482056431c8c2309b2256cb1485dd0bbe307c43e8c068c730eec44d90430e5e0c1c74983b3070e44b4a1e912f0bba26ec603415980220eec451876502b217de61184d1ace605e20acc01115b21cbc0ac4243819e0764008872f0486308c7cf817884872b640acc3071d26330cbaa8eae819f033c5a581591fbe0e140538a8a82b307640ac418b924e05e20acd61b019f090c0678159031617dc26897c11ce917de1dd889d10ba170c63944d18776227442e85c283172ce42fb8b3f031617644f385912f822cd40bc83bb113a217444d904310e61c3c9ed83ef2c5e2cf489785df06be4244239928883170eec4528857167e298cad989e709a2166c0c58c948bef076453183c78b4a4112121c1590022090c1dd889d10ba0f1c2e1c93902f110565f583f517f5090e3878b3916760c6c2c789e682b3033c0088b410022443cbe0901e819f090c0ac80cf082a31cc31c8e74882b00440ac8243082a17dc5a595130b8517de0088159048617dc38785c3082917de067815904860eec44d9043167e17dc5318f9d20222cf47598b348bef033c0ac82430bee18e680885d90a22073c0c38a4e8bef2cfc1dd88a510ae39bc2e58f8d09a31a9459e441595b2309c5f483bb11461d945a0910f1826105480f89b31845090e0ac801104862b645688ad7065e2b4a121c1590022090c613826b98062fcc1978c1c848700440ac870f0486170c135441585d63e62135c0110776227442e870f16762ce413583f52fc218e2121d10904862d020acc15903110f1e1dd889d10ba2b645698ad12fee05e20acc1590e5e0f1c1ab81d920aa2d2c05c84151d990f1e0ac8011184d0566067815903b20f1c38780110b86443a1e3c1d90b4a39bc39783570022428466483c71f6e162459e43c7878e5e1a0acc01102b10ed621a859f110905660ec83bb113a2174387824316820564a7595f11d020c6a121c3bb113a217488793bf070a57c41fa8a7882b3525c5338638819f033c0ac83b518e5056600881592cb60eec451886d0022134412185c3972205e2121cb4304862cca268c3bb114621b460f8bad048727bc0bc4159984e41543478c2e819f033c571801102b21cbc1ab82430d011056545809d17e5090e2e8870b0e8a1b7c1e788971a19) (ReplayFast.packedGroup 6 0x177c45c8eac9c53283c50c87dd1429279652389e49a47160c2bf8a0c9a1b008cbc04d07811e48b263bcc7700f231b25a4c7ab2eed24c65a48ae08c4f0ea418f8627126117be09b85ee96935e245a44ceb839a231a66bc7091a45332e10680ce93c30e644f04a69863e29a45124a13ab321aa43659047142658b258ecceb05e22c72660ce271c5a094c7144cbd8b76241a625cc4b22dd29361aa8a4c994f2eac5d38417175123ae0b088eb02bd325607d85b299230adc1299460912b11e410ac78310521df4400911b07a608ac3c983fd0c8a1b1c10a423983d6094c44a82b7047131a68c98bd69797018402d8854936748944d94277814e09da250c093013212825d8c6fb0fdd2d5e324913c8d2308843848691143e029cb6349cd939a5612401c6f706ed14361fa8802882f15fc2ef841689ef13dc2e986930a1a1b92394c709179515a621a87290fa9158e2b485631e712c7e5818b5729352c0e254847311592be604793b895eb1e5c402854f096e6064a3a4af1854e2bd2242c16302ca008406890688907120c242492992522bc4581825315f2151c7204b039cba151c71f4af19f36096412b8f3e893f05bc24f816d1dd12b967e0900104a63f92494cbb10a8e3d0c4948e4287cf118430b84cb07cd2afe5728af08cd33c6473d81691ebd0ffe1ff8abf16060bb458f43ff8cd20ffc6534c6181ce464262acc551c7605bc0b58e468fb31f6462dc0e318693166baa94c9055130d6082831497971a5c8264bb195f23ea2334c2f10cd12b9e573814d16052e36393873c970b12ec25c901a96e33ca478d45798af2552a527c5cf149d275637d89d496db5c0429b478b899e1e2a5b2cfd3096e3f6a5afc33105121aa432e4b4183b208da314c629165a4c2a304c26f0c112cfe2d490b88c531a64314821b0c852cb637f95110bdd2b267a78cc4955317341d34a798e5a29e23e8c7170fa10496191812495475cf42304a9f814e586a310c73111461d943104a9b8bbe180e30192e92b09254e0fc89528dbf1b7c34042c18b9e061c1bb82c12285042640181092b110f062e683c095334be485786a495270bc41748b4695232d1c1088ade910b1c0c19083231a9214dc44281388cc31c9c38386610685289e7e68a2694f75aec4f34a7986465b82111c15d0382088c9624183863e0ea40c195b294cf0ab415881fb176129962cd8885148f04dc20996ec944f5514b294a21ad9a293a509c39b073a5c9a4eac6ff0e0627524edd6d509391ebe3d784dc93b32d241be8bca939b448c26e49bb840e398a4dbd3db02f126ce18f894092f755ec0bc451b8ffa0522092c51b024925ce137966c92a7574c9c886e49167103c872463990d222cc31c4931875211f2442cea712611ed63f78ffd02cd139603c80dc815b176c0569554898b176c056952286ab291c66b408599220df45c640798f6a01e4205818100f21ed404289b524c625ecae3408580f206043da80850d26415c205948b03463a7a042c18100f21ed41aa870b0bb60764042874486ab06043da81d900f2487cb2681791fbe254c59a84c506aa2cca262cb4712a630e203cc1810f6a176c4b9807907964f240b99809225a07ec2a9927280f306043da85db275e073c4b9869b01622214397863106ae07c4272889d13660bfc3d98915213201e446e8015098a4a8434049b382e608344cd44e587761cdc399871509c9266e42e818a80f35b9403c958f002925ee2298459136925ce4428181014e05e447a89731fbe25ec4a98b3506aa3e724b9c88511ea19d40c08885014e596c398889d10ba062c4b98e7492f72d7c0c049738302029c3188f2b2f0d23d65108a98910b07640c047b58f6a033a368c037230517f610685fc8b7f229442b98108a4f49a40af832706e513d611080ce89cb31a462d8585243e31820c0c18101b90b0623195ec829713c4205814b261643dc2db90d309390606432818102f2586c34d82c10c3a544c4b990530e664d5410688a307de1d9449c8c3905021a84617869b07da439426984f509ca1b4447282df129202bc158450d8d3e25ba160c18102ef05dc545418191ea21947a588650776228c47a8179113a2174493820d12f6266c1ae870f26aa013434d89b904fa21cc416888518322ffc1f985cd17fe162c4af8a150662060429385dd0a0e143416085be910b0eec44e817912f623d443285d30d361d1445189b910ba249c106899b0e5e221248bc69b122e228a4cdc69b23820c1c7498cc32df609b4054869f253213a424986dd11ca1bdc4be837292f723d41dd88a310ca1a6c0bc89b92a5e219449cc69b122f0c1cb7d869f09e64a6247ac8f50776226c82188a30eca2274439885d0e1e298c1ae89392ab618744938f1f0d461dacb4a92e32f421b2c07b81b903da12b448b8faa927323d41dd889d10ba1c3c0bc861d124e2e4449c8ade92a70eec44e885d02f218744938f4512731c3c35190c091eb23d443286930776226c821889d10e6173453187450dee556c98b867519a523d643289390d3e23d249cc86509ee174c34983bb113a25bcaad48f589ee074c4a985d30d260c2c372903708d61bb246ad047070e0d5c0f8488586ae04f41988d6690f707c433a91c1037e319483c8e570d8a4a62432c3890f6b0834a898a9e8bfb21940bc438987120044a9d80cf00222f5c1c4c0cf0712))) (q (ReplayFast.packedGroup 6 0x10247728f0a822f033406a80d3119a3f1c06888bd1da2040473580290dfa1c0c0838fd701d636c423c85651f0e0d8c91e983d032209f41468f0b1f2e045c02e897923e20f44318883886c715947c380d101a6035445e8ed1020e3f5c23c808b020239ac03380cd119a3f1c00980290e021bf46d880271e9a2b1c0d7891306c63f722b2c0d101a6035445e8ed1020e3f5c23c80cd119a3f1c0808e6b038a22043bc87fb11410dbe7ec8565158d071601487010dfa1c0c0698db104fa0a0c0e24013820e3f5c29f80131fa20dbc0808e6b2f8e1db440287970ff63a8c7e9856b1e9a2df47c388a18b76526c7ea436f8202004c7e881071fae39ac1b78fd31142156c7ec92ab1e55228629f80131fa2041c7eb8e6b06de3f4c75188070ef6010c1e9856f00521bf438180d501a2034c2bb88bd1da211e479f436f8aae15ac5634013820e3f5c009836b89560a3e21f8fd2838b0dbc7e240138a7e00a40838fd700260a3c7ec85570ab63f4c7a688a108aa39ac03f90730c1a2df47c381c506d607547f548a188aa00a473581691e16045c496428f802600a42be88a11cd60a3c563816f067a478c78548a18afa00a437e8703114211042bb48a180521bf4381833d023a15acaa1428f802639ac29f802901aa034406988bd1da23a743b68797051e3d345be8f87038a0dac0ea95b4851f00a419e811d2465004e29f802901aa034c0668fcf01f63b4408088cd1cd63f1c15c80131fb20a3c0d881b51f0e3d342b58fd30aca3a743b68805247639fa2b2c16f24d23c2c18f925c851f39ac01e808b005203ac8be89fb03fa4ca2009cfcf019a035406988cd1f8e0ae407d8ed1020239ac01e8067011614fc01480eb0aae156c7e98f4d036a004c3c7917d02d2203c4fd8f0b247607f408b89551fa900a679581011cd60a3c7ec80f9020e3f5c06885651fa22284563816f25563c2c7e9856b0051228645080cd01aa03e406988cd1f8e04047718e6a8acb228406680d501f2034c4668fc7020239ac2b28ee39dc660f22b6c4a91fa9159645080cd01aa03e406988cd020239ac1478fd9020e3f5c0688db1158e05bc7858029022615b42b283df12f23c72450c0f9020e3f5c23888a09e8b36c43a24f1988e211d4b9e8fd4851f117c07d8ed1020e3f5c2238fd301f2035406980cd1cd6233478c8f1d08ca083406680d501a623347e381071fae00f41e9828f1cb23cfc3be8783223620044148ea304560ff4a7c871d0c9a4bcc97d4f3f819a035406988cd1f8e041c7eb80eb11020bac3c9882722364e1479cc53f1d450a3e3b7877b051e220278ecfc71f2e30f48a694649e3311c407c80fb1da2041c7eb88a188ea3f5423c973d1fa10b8673f8f8681f3041c7eb8fdb01f218047ec82e10bc3111c7e942e181a2034c06a81071fae3f6c45e8ed105c23f5478e80d101a6035445e8ed1020a3f1c77180d101a603540838fd7117a3b440808e6b007a019c0828fc70c023f6425680eb11021df43c1911b0ee220a472c84e105ca44542f08ea308cb114c7e842e1820e3f5c0828fc701a2034c06a88bd1da2040473584ad07ae11d417091070ef20d063fd846485c3034c77140f9820e3f5c7ed84ad01f23f4c07d8ed1020204147358fc7007a0d047ea84751e322284170940a86830404735803d020a3f1c1a081071fae12b40758f3909be502c41289fb0ef6220413e82831d993ce60838fd701aa3c7623884792c6a3f42753c4571fa10d067ee8f4f011601b40838fd7095a03ac0688db105be0aec86a8827104a208c3b8877b10b2003c83e8101187a06dc7e78f871cd63c647a6803d1faa046c753847902be5b347e883410a2e3ce44aa4c3d9cd627ecc1f8f9681fb114c7ec40f9820e3f5c7ed84ad1e3a3cfc7ea83e31e8a3b4407c80fd1cd63f1c15d82b5187a3f747e28827212e1dc4054848b252e3f444fd82409e8b3f6c0838fd7095a3d143c18829187a3d3a7a2cfdb1e3a3d140808e6a9e8b3cfc7ea81071fae12b47a28f4f820a3f1a7a2c3e3057630f47ee8827212e1dc42388e5905c2220279fc1071fae12b479f88251026041c7eb949b1e353d0e2208e6a9e7f041c7eb80eb09be11cc78d4f1d9e3a3cae07d8ed0987b041c7eb80eb09c643543638fdd0cae30f278ec1071fae3f6c25680eb01163c747a68069036e21643c78823109a137c23c8fd10bd2150c792c43d1fb13c7604581071fae3f6c25680eb01aa034c066810120f639ac033803d1e323f541f18f2520fa003c7c38fcf1e563c74a054f2b823639ac01e8fc7020e3f5c07580cd13f63cac74e876f0ef63c747534f2b823636c493496cd0e5a157c2b38fd912f23ca60b78f0a9e4b041c7eb80eb1046137c78ec4791e3710fc7e84f199cd600f40338fc70116041c7eb84ad01d6034c23a88a109be502c13e8283104627ec7e2907d001e4d647c3836d1f9d3b8e13e828d05063e5c94a8fc49db352847e24ecda52e3f12765cf4d16fa16ec7c34eaf88b23f62753c0a301420a0c0c7936f1f8939fe2dd8fd4830b156c7a641098c3a02c40c284d3021139ee383883a9cdf28fca36425b85d6084412d4a6794ce0f3a00ac2f910920052736c3311d76197485a91389caf237c8944e478bb65fea721c26d0559131634d88dd098a154271fc18706ed38ee9f584e51d7538b658084e5187d24a64948e549173) (q (ReplayFast.packedGroup 6 0x11c4010805b02d2137c7e88f4d104e0f4c0b0911b0a7e10921edcdb101fa0b0c2048e6b01ea0f0c14c8fd3095601b415387451f2e0a7c15283da881329b4832876086c703f48de82991fa6004c16181df037a3d340e08fdb0a9e06ec7c3808d037e3f3c0d6907903c23194255806d01fa39ac07a81691e1611fc869924f08e207c47e3891305723f7440486c32236615a161c2991fa612ac03680fd002636c40c781a30336069c7858f87021e0b0c735816902de3d347ec81bd06c6079429683e91fa20f4c2048531084a14fc0b289d5144e14ec2d645319396201a204c1a7081206f401f874524aa14c429f85610aaa15bc4fd80590c7a0a9c8f84531998e0582204c1bd081114b60de81b31fb610268b1855b023e28821f4c3c31cd603d46d8874500b6004c8c784991f2e4e3c987829f07b73f1c4fd975d1f890d8e07e81a31e160b0c735816f1fb203d40cd8f87034e0a647e984ab00da004c6d8860d1fb61d140d983631fa2016c8c78499261e02dc61e8fc7053e1dc45768fc486c703f40cd8f8703463c2c1618e6b02de3f643068fdb036617fc0b48f4d037a00fc14c810f011a3f4c1b183db163e3f521edc0fd034e36c43a282c31cd603d40d18f0b03363e1c087818f05323f4c255806d091e53c45788fc513f643bc0158fce86c70f4c07a84ab010245f4a058d110eee0acc23988bf105222f47ea84e309921aac7ee42c3a37a03f214cc0fd237a03f42698db11cd60a641618f0b08fe434c34d836307a3015c8ac4363958e572c164d0d300ae068c23f91d723b90b0e735816f088e3f6214cc0fd1b620a64785816f1e490a6674b847e81fb0a647e880fd058639ac2298ac685870a647534117a23643f207ec117058603f473542c3837a0584010836281fb045c35e8f0b05323f440b780fc822f06f414c8fd105861f1478581170abe3f640b78f42822f3b440de82c307d2057c01683d101e23f4c03681bd0f8a3c2c02292691f0e06440af810b006a008401983db1f9e06c48778fc50592236408b43db837a057c01683cb19b6230a167c2cf0992471a161ced105323f441f483db0812063c78580450a7e03c40458db108ae39ac033816f1fb2157c2aa855b1fa63f6c5b28fc91faa02641ee852d00563f3c72b81b90586018442c8ca3267914b60c78ed11e1601143968db10592081c296853107960db4a3545319f9e11f40dc81168a5b0b240c78ed11e1601147c381ab0366175492a8fcf08fa045a204cf0b14f20ca40de801303ba0f0c1e586271f9e220cb8b83211f0e06448438fc5059250621edca790a7e0fa414c8fd11da236c402f845707b6102404c8fd523fe39ac07893430efa446c21f923b1fa50f6e735803d00be14fc1ee83db1faa3f4cbf7907e8813017c0158e5687d30a647e88ed1002618ec735803d0812063c2968fd9158e05bc78586bd0a6214fc1f483db1faa3f247e945318812004c14c8fd10c7639ac2968fd902de3c2c56386bd23c61cb429f8113031e3b4401e843f1fa63f247ea8f03013236c42b889791e3a11c4b9e452d85321192270c1131259102600982991fa218ec73584531fb22b1c0b797a71e150d9e521894c85c303c4c1280a085333b4423c83ef09a636c4204852d053200ac1b3429987a239ac033847901e2022c6d8802b1f9e0b8413e925b0f061dec41488ad09c217fc36387d90ace2cbc0d681bd22a63d3456382c302d20a6478585310e89159e17f827d24b61de47e783d11b62073c48a856705860b1c14c8fdd0e8a4c34481819d1e163f6ca008f868acf3f3c078808b0026216400781b503623f6c7a68f87098e23ccb6642e19b6200ac7e783d11cd6019c23c80f10116004c2b3818f24261de43c187fb1052138436382e08acf36c40158fcf07a239ac033847901e2022c009958d0ace2094411882910261dec909864d0d720b8618882b305920b3c42c800f1f8a3f740d88fdb199e0b8235cc1d301e2022c2698db10dda1ae47ee82c7001e17cc7ed46b992061ae438ec611115119366d8802b1f9e39ac033808b165e5ed40d681bd1de63e1c3c78ac703220b1c7858fdd0a621ae22b3c8ad09c217fc3638c6286cf3f3c04a8097013259147c38fc5093a0d9c4c7452d881239ac7688fc70ace20042048e6b1f8e3b44296856788f21df4413888128ca53e413e82831f2e3b347ee452d9f8e39ac033847900920fbc045911b0ee239644fd82590f0a3c2c02e852d0c9a3f4c38e86bd0ace157ca07471d888e2b1a326cf0b07a612ac21381491d460ff438e85210a7e186c09d86bd25e206647a688691f0e06bc489864c8a5b3c2c033810b022604547a68ac71f0e06bc48984471fa60f4c25584271d460ff438e852d19b219323c2c16f02d23f647a685e107a63a8c1fe853f0c625314a7a440988123b422b2d4f51e99102622f844b1fb24aac7e943d1895e12b47ee89031fb50d8e009906884e711e43c241c5a37a3b4208bc08b04e65e5413e8fdd013e0b1c3df40f9a29a496a009c01301f1033623c92d5242500a62248fd28027004c01487010dfa03540688db1020239ac0668027270a2b1a066c1171fa2033406a80d3119a3f1c06888bd1da2040473581071fae3c6474e876f0ef600f401486fd0e0603ac06980cd1b6260f4a3280a104fa0a0c0e28f97031e3f147c381fd00c247c4139819111b6) (ReplayFast.packedGroup 6 0x3a7420f8773108218fc1c481490b2d080603f8ee4835b04ec7ec911b029248ea09bc5211fa601fc0158013035a115c7358137104e1dc474e8ed1081610b209bc13b1fb2063409b8ed0835b14bc09d80750be2535a0c6c07f18fe3f5c009842d00ea17fc07a818c827701d4298807f80fe04ea0d4c4511cd50636238848b0ada137a091c44d1fb103167e28b451f8d01fe89f807f1fa2063c03a819903a207647c38123018a3d32091c02b035e048c30786151fb63f646558b490f31048e73580ed00ce022c7eb812306d6036a091ce6b00561db474e40db835e00ac3cb87a910b243d499b82b3072a0ca41ae83b71f9d01fe03f80ed07b501fe0c780750bfe01fc7ec80db08b611247eb8fd30956033206dc18f005639ac91e86151fad01fe03f8f4d0332031403a40a18b763f6a03fc07f0a863f6c0cc8f8700ea0764024818f0056036c05087790f5252bc99b40db88f2183c7eb407f831e00ac0cc8f87035e048a03acdb100ea01fc24180da82af3a74076923881b7055c0c7807500fe12f401580130a0a036c768845d0dc639ac7e382991125036e03a807f097a036a0a4c53f0401036e02b849503523d1203fc0130292021c73580db1fa23f541ea8075005611147e984b100fe3b4474e847706821db203fc1a300ae01fc83381499faa01d401580131e9a1164222845d1fb23f4c73585470292011c768842d08e241020a4c0db1fa200ac0c7914f0277068c76840db80ea00ac226845108763f647358fd302763d342a384811faa011c91d8ed1101631fc839819f01b504ee03f981280eb04ec7e88fd700fe604c7a6836b02923f6c03a8fd9031a14fc2a38fd3099651fa0c6c13b1fa2017c03f81ad1fa606340d78f87033254aa0d6c13b1e35063603a8fd91fae00ac83b81510eda44fc4e48e6a82a320143cb8425002e05420a4c07f02923d34089813b054d05267eb80751fb204ec7e8818d029239aa0c6c0751fb2150c0a28fd70c02177409d8fd1005611042b98a34829300ac14780f5036e41dc57a94b88277004c0c681491fb601d47ec8fd702763d342a184ad0c0200ac0d98cab0f4221342f4413b802606f4043813a829344fc00981c11fae04ee735814903bd01d67eb807f0056004c0d68fd100be115421e8e6b1fa612748ed813b20ce3f6c0858f4d0a9e01d4a3a449d9cd600ac0c781a303323b447c38e9d0eda1ea449684e102163d340d7817a835b06b41edd13f1cd506b603f813d029300ac0c781a3029106367c3819929fd055e03f813c829348f4768407f82924b6c03f81491fb206b47eb85210816115c21f8e6b1fa6063409bc20100563a743b988410eda1e5c02385931faa18047ed86bd1d9501fe0a48fd9035a3f5c290802b1b6214fc90f83d11fa60f6c09b8135299e115c2018e6b00fe41cc42085930c023f6c23f81c103323b447c3804716fa3f547a6809902ae23aa1edc1ad02920f447e9921f0a7e3f647eb85210056004c2168ed107b63f4422b8e6b00fe21042c986011fb607040ef43db9d46012423c851a87a310fc96d436f893a47743b042018a82151c7ed8f0d1e9905260d68fd70a42004c2998fd1040211c40a482c3a30a39aa0a4c02b00865f1c3b787ff02921782100c5331fa206b47eb85210056111c7e983d305860d8c735804304025f1a1b1c01323090b0e2998fd108f20632152d7c708e60f54100d4310edd06b6757844f1e59063623f8ed081fb5f7c2ca40db96fa3e1a05dc547008f5f6474e402b81fa39ac0d68ac71fb205bc78591e3022606f405d8fd7002600ac275804701b602540cc8e530319036e07e8e6b035a2b1c0158fd902de3c2c062d44f0d79011e05d8fd7054a00ae6d8801301763f5c0628ed101fa39ac0d68ac7037a3f640b78f0b00563f1c02386bd23c61cb408981df03ca063c0cc83c31f0e0b0c7e78c810efe036c7e28c29124a487c7ee933f1f2e27ec10042c381fa39ac0d68fd902de3c2c0098ac7037a077c0cc81a503ca478c05d8fd7075e2584b6b42a7ab163f42023c4fd03be069436e402b81fa39ac0d68fd902de3c2c56381bd01763f5c0098db1005613f4370930d03bd00ae6d88047005602ec7eb82a58c1e03f473581ad158e3f640b78f0b23c6044c0de888319020dbc528404781fa39ac0d68ac71fb205bc78586bd23c61cb408981bd018a3b4407680bb1fae004c0ef9255031e06647e78c811f0e036c4678c291f8a487c023933f1f2d0a6613e8283051a3f143488f96823304f409c81190a69031606281a31e1603f4735816f1fb206b605d84591fad03f605d845d1fad031605d8fd7002646f473580c503be18547ec8ac702de0f4478540c5a37a39ac03380bb1fae31fc7e881ad037607040df81bd1f0e3f6c7e78f4d011a05a4785924f08fe3f1c238848701e60ae47ea83d509661e1c2da40bb81fa02ec8de8e6a817702ec16180fd002603140ef86110ba63f642168f28818b0b0c07e81bf037a15547a681e102d20f3c9278f0a81770b0c14c8fd3095603f40098db106c617fc2aa81dd08120f6c73580bb0a5a004c16183630aaa07741ed80bb018a0f0c6d880fd081209f43a282a7054a3f1c4fd97711879155607e91bd037a3d341618e6b158e05a478585318b4a04f21edc3630bfe0b0c14c8fd3095603f46d881d3081239ac07a83db0a5b434c05c94e31e16)))) (q (q (ReplayFast.packedGroup 6 0x39ac7e38455052e0a847ec8fc51f2e151c83b81ed0eb503160d780751e1604348fd81af00ea3c2c08680191faa3f4c258806d012200acb5694750a8e3f6c7ec81c108aa39ac01f916f07d2036c3b6402983da49ba013c45308b23f4400c8fd500563f5c22f8e6b2f8e1db43fd949a8033009c22c80271fae178401580291fa2031473597c70eee20a43b688050ee203d403380c700323b44013822b02623d34a7a96cd037a00847c3808d027606cc7ed84c7270904ee25580990026202415980e909923f7468386ab05763f143c98fc708e24dc2098c4ab018e03f401580291fa2031473597c70eda1e5c3b880f500ce004ca3a8fdb0b760be47c382b3011a06bc40440fd80ea3c2c085810d0ac9031e0148fd10056031c3b697c7018a39aa063c53f00523f4401388050f2e3a8c7e9855704023f6a062c1c5003300a47e8802700ea3c2c062853f0032031c7e9845b1fae002c07884791d4612ac0c7819122363e1c413919d047d031e00c8449004d0066062809b00523f44013802b1cd603b406385571fb608048398018818f39ac29f80291fa2009c03a8f0b00563f4c625876d100a1e5c90e80c716ca5ab40c240c580ea009c0148f0b018a3e1c0c8800b08b60632062c0291fa201d4785802b2d9a3d3408685bb1fb6031407e8fd316ca028207ec443004d031601396cd1e9a16ec7ed80751e1604340148fd100563f5c2f084ab014351d42a787a1101e4872014c453004f00a407e802708823f42013c027031e02847c380c51fb606cc03a8f0b021e3f6401592010f2201163d4817a804f03f40228ed10052013c0628fdb1fb201d4785802b002602d4243848b1fae3f4430085230262164c29f8543004e41b47a6413180ea3c2c41f879719aa054a07ec0451da200a402780c51fb63f6403a8f0b00263f4c2a080fd016a11c4243848b1fae3f4475187fd207103f60628fdb1fb23f4c01480751e1602847c3810f0056063c09d8ea6805303147ed80a11f0e01147688fd908c6004c6d88e6b005204c40798fd71f8e12f4243981f062e3f4c07e818f034e052491797d081fb150403a8f0b005631fc1c48fd10a4603f466641538fc63d32062c0c5008a3b44247848d1e89031606280252d090316b9e8fd10b6e01d478580a11f0e043c0228ed11fb200ac0098db1016a063c90087910f52069c61889f502f606bc0d88f4d1f9e48548ef40a181420114768819b02a601147688463018a3f5c0988fd90c02177403a8f0b14da122c2468fd12f26148c30b8aa482a703147eb80451da2063c231813114da12343b0869b1e8904c673580f50051031600980451da2121c25e9205008a066c768404588c604c40228fdb018a39aa098c45d00ea3c2c0ca800a808b39ac07680299fb23f5403a8f0b1cd600fc01580451fae1804256916f0eda1ddc402882909be11c401480451cd63f647eb80751e1600ac01f916f0eda210c4028601095a60cc21f8fd30a8214a421585e90bce0f640dc87d0808b01d47858e6b007e00ac022916f0eda20142408fd9005300a47e840459b62120a014cccd2b9a3f4a00bd7d922dd002e0058fc702a639ac00b81ad00c200ac31f889304fa0a0c76c400b82a6089c13e8e6b002e06b403080751e1604c40878f87012a04347a6800b021600a47eb80f1008a00ac00981571d3a11d43b88fd511da16ec0fd8fdb1f8a12b416783131fba3f3c0dc8d06835b054c01481ad044f39ac01588928263005c01480751e16011401581531cd6055c74e889308e21dbc13e90e3026214840d6863f044d06b613e809b002606b44f68ca282a7115c00bcfd71fa2484c3be8795223600ac03a8f0b008a005c7ec812f00ea3c2c086810f1e9a3e1ca0a96cd1e723f4a00bd2130efa1e5407885232402005c13940299fae03c403a8f0b008a00ac0148fd9051e3f44291921304e61df400b8152851f1b1c7eb80751e1601141478fd508ea12a4170428f851e00a47ec86c71fae01d4785804500560a647ed8601095a60cc7a14299851e3d0c062c09900563a742dd80c51f0d0a3e01486c71fae01d478580451fa612ac170847108ea3f541ee96851fae3f4c2558fd90d8e00ac0098fdb0c0260cc31d8e6a80530a3c01486c71fae01d4785804509560a647e8847905c10a6622a828f9fae00ac735923d08c9080603a8f0b005614fc2af97f31e9906b67358f9700563f1c4fd92dc818b01d47858191021e1db43b787a90ef603140bd418d80ea3c2c7c381911cd603b40158fd1247a16f47578fd6818b01d47858191002606cc0d88fdb1f9e131c46888c30189052603a8f0b021e12dc2a0884482773334b489200804f10fc223802682675f1c8c08b02804f01d478580271e9a04347e88fd71fb200ac2258e6b2f8e1dbc8718132804f06f48ad81bd1fa23f5c2ff802b1b6239acbe3877710522c0c7ea97470cb61944013407f888a3f5a03ac075027601fc96d813c826f1db43fd890c80eb04ec09b8fd708a239ac03f8c7f1da210fc7e9805f1fb200ac74e876d0ee61e5c42080750a42050408981151e9a3e1c2a38b7c80eb04ec7ec80750bfe00acbb485931e9a14fc35e4137887e3f4c03f802b002604dc4138771035a3f540a48ed11d3a0b0a0a4c48b085904de21f8fd3026e080409d8fd90956017c03f80750bfe00ac1b18e6b01ea063426f8ed108e2) (q (ReplayFast.packedGroup 6 0x3f439b889d10e605e41ae952f18722f6c606810d0bba39f42318122821b036c5ff858b0e6e226c821817901fa2de4086412f8b9a4a9407e412d84da0eac1ba40fd81b62ffc4af8963184604b460685810a121c4ca2b889d113621744168873283e2fbc07e81790262187449389f707f20fcc3ae8b4702fe07bc5e48263135e0c7440a868c81fb554c07e812d181a036c5ff858128ae2274416812f18320cc497c40fd81b62ffc0968c0d0b02308ca2b889d105a507c5f7871301f904be0968c0d01b62ffc2c09457113a20b450a93c103b22a1a096c12f18564504096889c8267177430b412d81b62ffc611812d183204bc615861b10ba0fc45f785d3187213c4388817912f603f44b7869b1e3d04be0968c19184610d42cf8b4f09c904b60968c2b1846036c5ff832f17de13948a0889b20862274439885d0c361c442ff81790262249c1f7820d0a16449ca97831f262e30e2096c12d01b62ffc2c58c230e6e2274439885d065e2fbc0bc861d124e4f6c10683ef2aa6449cb27412d81b62ffc2c585ff1846259403c832f0e6e2fbc44e8873025a04bc1f7843502f2187428591272a5e4c1c13683ed0bf62374872412f81b62ffc2c588af184504b606d8bff0b1617f461140db92ca1c2c06d812d183204bc1c4820d0266308c432868f2aa630aca97872b063e4c1c36894c502f207ec01c861d0eb2256402e8923103a3032099c12d0ce230ac8a088a510ae30643eb8a15181a1a9461c412f987204bc61185d9026660346064133825a3064b12867112f504be06d812d183204bc0998c0d019e08343ac8178826704b40998c188277533c09bc3ef136d04be0968c19025e3034099ca150b221cdc45288570c0a1774a678a4507de4f8c615412f825a30642c29457114a215c30285dd0a224acc558412d825a42a40978c2313820fbc61c870f02634d540bc412f93d642a4096c0db025a00442e8870b0c7a1d12096cc2309ca308c0968bdd1872144409786190c3630ac3958e65063e4c7a097ce5b2a9d04b661c870f1846036c0678abd02f1048eaed810d8ce230aa06dc10d01b630e2086c5d70e16419478f40db87762274439885d0e1e05e408680db184504367528e470a1503f6439885d02f2036e4fb8b4709ce3cda063c6a328cd031602b8115033e04e205ec5dd2ac10286119800a80ff05e45c889e280eb3ccc5bd8689070e280c13093048027004c595405b9d22095c7fd404ba7063a42023d2692ebe5a9c2e0402d861e0884b27802b005a011c1ad8fa4808f0bb41758ace805b00acb2782212ca20c3c1ad8fa505e22cda015d64f18d200ac1789650805757e4b2796b12d9e5a540bc402795aa084459e40199c9a3e0412b8f84802f00b4019827480271aa43518b288017002c78d80271fb201d478580131cd600fc00580191faa00ac29182a500fd004e225800b8016117473580751e1600fc009818f00b600647ea8fd307ae00ac02380bd1da2438c0cd8f87021e04ba005c013031e002c7688fd70096028407a8016814300647ea805b1fa648ec40787770026063c0058ed1009601d4785802b15e6005e3f18e6a8027016c0258fd300323f5403a8f0b0056004c7eb80a120da39ac01f80f5002d02860098fd700b63f4c00c8fd51b6217fc05080c51da203c423a9060818b29b42048497220902860098fd700323f547e984b1018a39aa009c04b018e004c0de801924be0592009c0c7009636c405080c70c1e004c02581bd03ba01d430a8b8d0c263c2cacb92b527a61cb447482891d760e1c1d784ef208e41245af40c7809606f400981de80b7012c0de801300b6077c29f804b037a36c40b280a193aa0282062c0191faa01d4785802b007e03d4099916f1fa21ddc41484df08e211d45fe8ed081430064b66980480b714fc02581bd00ea3c2c015818f00b639ac01f80a129ea03f4b66811f1f0e293c30686151fb63f5c0d980f52ae1028629f804b1fa63f642a08fdb01420084bde40a19fa63f642a08fdb00b614fc02581bd1b6202840b296cd13aa293a050c18f009606f403a8db10baa183c0b28161001611844ea80351da22db48a583e10932107a02dc53f2cf2012e7e980131e9a016c025854f0a8e3f6c7ec91db031e46f4768845b0015012e0258f4d00323f547e980a1247502ee1b69666814301d4785810d00323f541eb84b10056004c403880b102641cc23397e928ea2df4be583291fb63e1c7e780950f0244b49e3405b9e9a3f4c00c8fd500ea3c2c0158e6b007e016c05d923a80b739ac0258f4d1fa614fc2a785471fb63f6403a8f0b007e00647ea8fd30056016c7eb80f5026e45ba02dc60d009f0704b6a404b80ea3c2c7a6810d00323f547e984b1005611c40628fd700b63f4423b8ed1009e39ac0508fdb0382183c025853f2da9012e025921d0177202c40790730eee04b4b56404f80ea3c2c08680191faa12c4015804f14da2fb422d818f1f0e3f640d78547240205443c8405b9e9a03147eb8fd300b63b440d480191faa00ac22680bb1fb1016e7a680c51fae00647ea8fd3096201d4785802b1b6231fc0cd8f87035e016c7e384511cd600fc07981230a8e45bc0a8876c80b731fc02d91b907c1031623880751e16043400c8fd51fa60f5c03680910056004c23a84731da23f4402d8bfd271e2fb40c781a71f0e06bc06280f501ee) (ReplayFast.packedGroup 6 0x306c60e8183063a0a94609433b863a304c1a082cf0e5e0c5c34d90c718390c76338831d0cfa306a18ecc1506261b1c16783410e2242d4a9f831c86272b5c19d8c1b0626304c5d588670ce2305219dc3130cfa304a189cbab059e01e460d833b06d619dc60a8ad70d420c4c14c436b980a0dac5f38aa906810dae5fb83638c3a348c458433b859e01e460d801717561b1c1a086770b462b5c60a86a12d721564119829910d2118c1f7885d10e64becb2b820d04c20dac1b18be7243e43a45fb813d29920cec35d8f1686c71eb41b1436b8682498cb628be70f5a2fda167c36b182605e41b68c19072a0b3c5ea436b97aa0db460c8179183a0dac60a8ad705e25a543378c1a87372234ad54395983a2f541b68c19068205e44a28e470212304a1b6c36b0cea30521b5c36b18360374322836b183631d444e8873183a2f540bc861f0d621a245bd904704c2580c5e0436b983a19145ea867f18320daca2d90512a3a2eac5e0831f02f24c5c4398889078a0a3a1b5c8b70eca19fc60c864517aa05e4add828e86c74b6c5fb434194fe029c061431d97820f0c399889b2086228c3b28c1904fa251c4a58c15183a5614a8e86a903720e6c47d96292e4e445c0bc431782f2187460d8c1d19965502189c3ef061716a496d42cf97ce0c2c167894486171a8c60e42e18a1e2992167c2cf05c2306c185870f18390c2e30e87330f6204c2170c61d0b522b5c17886cd1112217488c8632859f0f0c5fb97f710b621c4ad8815718390b0e1808e42854f32dc1c18ab6854b0424a8f42a184660a6e00581f3a99207ca147d64b0d9909d628885cb0b8a12240a740f181e20332139c0ed266642aa11fc6a3117104ce1738c3680eb537405389d8802f0a9450a8275002e285c03a8a0f026608fc139401793c609d41528a1514320a3c1508a0d0cfa283c00b84d305350a861478275054a28541508a0709b2005c15342a184ea487c147c9e3054a285450c867d141e0a3cbac82a0851f0a9450a89e30cfa283c14784d3143209d414dc95d0bba0a82147c2a713c609d41528a15143219dc5088a1b0fba5d641f787bc84e701d450782a504e6285213ac275141e01d450b8a090266281c1fa82a5142a28644f1829b0cee284438b86a909ba0a64ac1885b14021d2c4388975051e281214dc275141e01d450b8a090266281c1fa82a5142a286450684d90fba0a6a13ac67d1432285c1528a1513c605e488b8274854f19f45074133854e283c099817905862aa44f342c394320a9450a93b313c50a9e33e813388e20a9450a8a1700ea04cc50742a58cfe285c03a867b141d0a8633b8a1b142101fe1fa861b09ba22c442e8638802f18c42ce87070d8e143c46585cb25b635241f78e29142210d47c68017110a250203ac72f00ea1cbc0bc861d0542285450c807f07765504451820d1272033a150c72f02f201d430e8a1900fe550410690c70d36033a142c28502f101d650c8a17140a0a9450881790c3a13941dd889d113621cc82180750d460a82152c1790c3a285c27282a5140a450444e889b10e6410c50c86b100e90a9650c8a172282228c3b2889d10e605e430e871120a608341e184e51192231403f86b104fa1a241308e93260e28545019117142501fe50b870f00fe279a150c67514290a6e33b8a108533243c97984dc851f0e341c7817914063c245004273940e28340bc8273080a222c44f914104eb19c450842738d46286211fc23f00221c242e889c10c821d1211fc8cb14161c4c20882730c52278c4f3823f1cf109ce5058713140e2834b2682718b7e1cc208cc4110ba24aec2d2805d023108fe50c82358d4605e2099ca070d2e19c42068a110e2204cc11a862102f108d62e68a06826704cc2be840d0ce21a5cb2685d309e2079e0f391bd0d4d04ce3388a110afa487c47a85d309e228640999598844f1c1446f97128403582c7dc41ef96b63a120bdc72d267102a62e68693015205ec48385bb10061d120e2d787159506b6b678c26835324c46cd419594f6283a0c6c7450dee0dc2054c5cd0d2605ec0548cbd0e8a1bdcb028271120e3b4c27c846b0dee3b4c1b988c7230e0c2ca6f417b8d2617343a2869302f613cca36417b89e605ea0c2cd293052350a0bdc6f5269602a42e6869301f640da054c6930b9a06140bd8c4f25921d149d18309031a0ac415580a904da007451f86e4831b05ec34985cd0e8a1bd49a592c92746313c0c295eb031a09b414d8e6e831b0c2437b93a30d260ab41b880a90f021b942748e5311ca0374ac9417b830a1a4c2e685bb08d606343a286f706123b4c1b98377118e02a427d817a831b0614236846b0b760264349803300420c9c49d8ed306ee231c46080a90562173496494c4830b241c2e686930be905ee34982ad05624f54137895482af061c35185eb28fa0984231823506ed042635185db0d3604220a9c20d135505462fc92ae8293161c2ef9300825f315c26c8c78824704ac5d3410d976608cc56f40fd81fa1c240868c190b9204bc0918f37256e1a645a3412f8e12242478f4123821a30642e480db17fe04bc07e8011030e4bbc84485530c5a30342ee85811872559439a8127070e45448aa8374821b30e40868bc901b62ffc2c587371136410c451886d113a21cc56f8179024630ac33880fc82474c5c4f7831f1765043606d8bff0b16))) (q (q (ReplayFast.packedGroup 6 0x42e40938019257e1974091833127d608cc30d825b1e5e03ac1ae828916be0cb497a891114360a641d0820f10d221ac439888b0d961b3425682df05e644e4b7e96bf06361a6c49a8faa81d7005c33f83312172048c075812b2a3103ae53a828907320cb200cc67d0cfe060c85c83ef0032197409193eb16be0a6200cc0bd21721c9421f844f08ae060c33f867d0542049c38385210a1e487c42f95a10aee1d0c2d792692e2603ac23a801902de005a00cc3cd17fa00641588cc10322525a075c183017a03ac23ac3cd1ca903ae383872f01d639747308e5f1c9a48ec403877b21ae2ff471340eb82de1654420877315e603ac82e42a1824e0834a6284750a1e0a8495f44758cba048c19893eb04664bd4144446d82de0bba091ca01024629ca235cb33166a0e645a54465816643a405a445b87f204f222ace7302d6265c72041838cfe060a228c16d02de3b9a121c2e31ca9060e0c184510e0e19dc33e8c1f0486152c5e2837d30122d0a121c6772172090c5fd867d183e30ac00b8beb08b6163422a445babfe2144c08845583b20a92228c1830cee3022226c027180d112678980031e2242347874441ac8a23da1d5d1bd23da0ac2113c0330042427449b41838cfe089c0c142438e4a090a113c22702f10a8621f9542844f02f41e4822684875b142878209087e0fe2113c0bd0536191435d822721720f340e781d503b2090c13a429b8c8a1a84a8b42759fce400c12982571f8646ec74d42438502187c00b86450b1a090c8ef811f0f8a149c1048bbd18fa300c5d383990a91090e140858d0c8a1aec13a8c7d174e08cc7ad8ba70466191463e86bb02d605b412191851e2d09d638385d92d8a4ad40cc82751f25090e32286bb18fa2e9c1198e76844f1c9485c870703e70934011802f006e081428b8226830719f4603867f181a42e45d4825b167a1c1cc048be505ce19fc606861b21722ea43ce81d9030502f633f90b9017a07cc33e8bac83e742e405e8acb053602f4150818303b242e45db82430d5207cc39e870d0df623e450d95830bba1d2c1e38ea9070e04f42bc83ce854342e45db82430d524e545d4873d0e1a5a1cac18aca817b005c12188f9272a42e405e82a115a902f614d84410486186c0f9873d0df623e485c814d05422b8c35483ab15a614242c18e67082e2b5c41e80bd15a10eae3f792db07de11341d5818288830a6c121873d272a42e433e8ad9180e309c050814d0d521ad47558f708537090c47c90b905362eca21ed4c5267d0a6e1508ade84870a6c121873d0df623e485c8baf185e2fec97385d107de19f460f867f1ede30ac2ee865302f10a6e47c843d17d60a0414d8c2f0bbe1cf4386867f185613644bd9092887b23e41218bfb17621cf2121c8f9272a302485c939511f21cf437d81f3185e2ebc1218a83175e148400b813d029a3e0c2c18ef50bba177c98d8a510549090e28481f303b20a042ef92f9105620dc84d801683e723e40f9843d048630bc5fd867f08820764140897b082d11060f988f90486197221ec1f3053723e49ca8c0883e707cc220939504862fd20f9c43d0e7a049c37d88f92172112448292110a720fbc0f9800b04660a6c33f8adf054a113635485df2d0e273445b867d0eca10145854449888210f485c88f903e6002c1198ad28883110414dc43d15c608cc47c90b90535110621e873d0882113422480170b0605340508eab1ed911260ec844914a5113622081d9272a29f4224c12b002d110633f843d272a110456a823321723034354867d180e186c50d87d100160a642ee86b50a4641ba220c43d272a42e4140857f0bbe005c0a689bf205510f609392d1087a23e49ca90b914e62edc5d781d90cfe2ecc3548ca6887b42e409180168843392474c854f1d290eb61c68c4283cf0d741d1411599ee15f496d8411022a301c2c48016822b15f496d840325a2079c0a7811507de017c288893f0e1605e427293db11be250443088a31941079e2be84210afa4b842e6857d0e5e08dc2788817075a28dc34b840d0ce2079a1d6c3ad0e5e08dc2be83bb113a228c740869b137227a427b893915290eb6387872f046e07641dd8921113a228c42e88730eca10f451b89f707020eb221ec72f046e0764490867b1c8e27f452a83ac88434b8450e42e38656127c210816b05c510ee7b181691d050cae1958e3304b2095c780442d9df638c412b8efc8033006472882531c9d108624f944c8813066409e43f98a1e1f521f9c2a50b0e13643638c2f12f622e21f4ced701ee03bc71743dd8d2a27ca1edc2f12d290f661cc9670876f2b4c0958a5287571f741d584d30bba25721d5c5a70ba22734adf881107de134c210853d227e11821cac5df0afe18121b6c5d1138217c47b7436b81523b021a7c06b15f10d06a608c58844706fc11141af835e5dda19dc0fd186d0c76b718afe862f160436943138b923e9a167c041108e3242152c2811836060c60c82cf06820a9460a87110626304c18b95a302f223d448b87308627060c33d8c18854b060c60c866d0502306c1678183183230741dd88a30682304c18b893902f10a060c1867f1831060e0bc8341063a304c30e8c1d0d46060c43088770eca0a049ed869b06362f9a0c1c2cf06260cec60d834f217215f418e8c131062060c5f38b3f277a2fdca0f8c0483070b3c1a083130676) (ReplayFast.packedGroup 6 0x276a028c0050a7e02f485c80472ebe005c152858715520114383805107920f3462a85cd240e05e434b8221004e064421d97550cd208a441d947f08d6133c263827f1dd63172028c67d0e0e050c41d805082874b8409e4051854a001429f90b9008e5d7c0f94047800a005c15285870a7e42e438385cd008e01440a1883b0cfa5b240bc819303e72aa400b8005217207cc59a8b330ec62d2a0f9caa90442001400b8587155202f400b804521720f348698e552eaa199a0c9c0bd1552088400b8045000a42e4013819107920f3421d975518aa19a4235826305d62f220a1c0bd0b9a42e4002853f008e005c1528587155201141e3813d240e57ac1e48c6520f21a5c3608221004e050c0c1cf2f04224faa028c5cd2172001429f8047002e0a942c38aa9008a060c1e38051240e57ac0bc8697004e3cbc19893eb27660a220c1c0bd237a001400b82a50b0e2aa402290b90e0e20ec33e96c902f2088433b83cd20d61aec0118279049a3b3c87f827482cf19f411041439e0e3ef414441219e0e3eb479782eb0661043e2c1858717ed034633b9240808b043c068804518e503460688f4b008a0de406885cb178e144496d846f0285043e96880d1802e01141db813d000a14fc85c80d1159605344cb8ef481a3005c002858315a502de1378370808b001400b80450b0e076414040458cfa011202bcec51ec608348bf8a8d0551011605e8057002e001429f90b90e0e0f0c1e483cd132e075402280d104fa063c7ba8f63057202dc7a391bb1c924c248888ec4816f0ae40c7801722f63b148de81a303360f8414f8e491e7a171c33440458a7e265c0c78017044203447a38f751ec60ae48bd8ec5237a068c0cd80b71c92009c79e803b01e6043c7638081008a1db2068c14d1595015e383867d301239d42a58ad8804f088477a8f07029a0712002c00515aa006600280270cfe42e400c8ad100ae0a045658adf09b219dc56d8ae30e361aa43fc9093073217749578acc80af076400c4027800a19fc33e8019004e19dc56d402795b22b7c0bc8707086e602455d4019817a42e45658725002e294c00c86770cfa2b6c56c861b004e04f456983b700ae2b4406882810b1a38f41e4907918ca093c6198ef524d206f477f88bd0326000a068c67f15be19dc56d85d315c60e9c35482851575015e00b88330b1a0a944de9269289d009e33f8adf0e4a19f456c867715b642e45b5921f05022b4426c8027257e0fbc3ee8ae2804f0f4422d40198e4a42e422590cb2865001633b8027217202f40c180050cfa00645d4823300ae53140b194c1111e034400b8455079a11b2068c0272172060c002867d00322ea41198057298a058ca60888f1c6a3c54774809d82da005a02bc20d00ee2ea411987cb180d009e0028c08803302f40c180190cfa1c1c39c86b72a922f1a00cd0b9017a060c002801900ae19f400b8997079a30245d48a7d17ca301c119809d02562fd4090802701a211440b48f46824302f485c8341056206443a184570a79027653e8003013a2cf41a081f308ae1174225844880a304f402887b481a32ea46048b3d298e301a02bcaa9000a060c31b4019830642e433e801920760934a60824f2992008c06984648033060c00c82211552325200cd1bd000a060c00c80d10242059c02b87b48243060c05e813d024106461e6824281a346f485c870702c60594010803501a2039405984390d360e9c747849308c1006600290b9132e060c5fe80bd237a00140c1801902430f3472a82e3002d00661bc84b4800b42e43928019000a04841e883f88243143c33e8725017a42e495f843f08ae550c1e68226821b01acbb54063821a30aa002c0bd030604f400c867d0e4a42e41e68121000a112ca1940058306018c531818300c6006485c80bd0cfa04f41e682272e2e07cca60842d04fa048400283c90cfe0f0c00b819106c231520f9c32b20760934127834121d2008c7614121a3be432c1134005817a0f2409e90b9000a07042b9844b046208b2002d4410e0e42e405e87250cfa04f41e68121079219fc225843f088a10bc21981f3298208842168005044a016405e813d00060f2485c8193045908c61bf8bc4845b277c54b8ab3153a0e6462a40058e0e07ec2b186bb26fa0b7445e8005053107ce392870703e60caa113c033298a09341954121ae2e048428b94c508965c4c1954063817a060c09e80190cfa1c9485c870701d6018c1168231089610fc222842f08660f241e696450656089c8ef825b05362d7455485bb192a0a6214dc12d117a0014ae682999a162faa12dc1c10376388c1b94231817a19f41e4872521721c1cb22825a845b02f41e480bd0cfa088485c80eb027a1c94383964504620cac225825a80c7060c09e80190cfa19fc116806284b7146411385172a85018e05e83c900c50486934825a80c702f433e8221217203ac33f87250e0e5914090806306e649a4118832b0896096e303857284630f3405e40638e061c0419383252a86112c21f842f065624dc7508062824302f433e8221217203ac392837506e20484381954308960f34195422d817a005c1ae813d21720f0c13e80eb032305e435d829b1e763c5c119822d046204345d38bb7175a163438b8a1b2b060a943a585dd037255841d18ba50fe20fd488f91471f5d03ae81d94c30f81006633e867f0306)) (q (ReplayFast.packedGroup 6 0x34619d80dd185a2fc426c813302f902e60c0953c815f166c01880b92d5d015e2cd92da80ab00e446d97ae806300c438580550fae015c396850f130d015e84294cf00ba4f7c35b859b0a1e38947d040318fae0154396850f0e16036402b80310e09015e06894cf0806143c5238057026a1cb43858039218603ac05780550e5a536c06894cf0a1e291c2018057026a00e406c80eb0fae02bc02a872d0e160574103872d2672037c1bb819f055e1b7c15440dfa2925ce434040d180ae166c28785cb0a6a352405e40578b36487c3eb80550e5a143c385896d01a242149ef82090e86104c02b89f912d2037a075c59b243e1f5c02a872d0a1e1c2c06c93df01d625b406882090e86037a075c70b0e5a015428780d90fae4f7c01886b705c2081c74980af0d0103662cd850f1f42056c02a870b264a305c06c893f05c22f1a06cc96d210a1d0c20989f9007102ee396815b024a02ec1a640af815e104402a850f0e161cb4057859d01d6352442f80bd07be02e4b09927d01b2238c10382f5087e4f7cacb973d021e320c154410f80aa143c385872d015e16740758d4910be02f41ef90c50172584c93e80d911c6081c21f857722ba0dc49ef95970bba04d44a0861907de0b7c0878bc917862f145e68a1b1599043e0bc810f116e0484319885d11120a3c5bb4121983e5804613410f90c21d9409d828f184502f605e813881d702bc02a872d0a1e1c2c3a185d70bb24f7c1ef867701bf18bc57b8023137502be2ce92da80ab0c7c1908055015e166c06f40af8a1e1a6c05783bd00ba215206fc50f1a921d0c2ec8bcb257e42041fb4055927e01542cc85d111090156190893f00aa0b840f040559e960c8418f805501be49346328eb7044a398a06fc93f01d60c841918039063e143c3a1810f11a61a1409c907901be0f9411191d528b1043e49f832105c103ae02a8321064624fc01c8f4b063e1cb41e686d101d61d0c170850f0e1604e4632853b17fa188a075c321063e1cb4287870b249a0c3471b4055927e3d2c191831f0e021a6444c841d0c86325407583cd18ca0152075c7010d3224fc191841d0c863d2c44c8c950e16299c082905d1c46037e0ae833d066609a2068c4032109015e229872d02b6015a05ec15b0e5a3d7402bc43f2ded015675b82ac80a325cc05340479ace1d12022cb8300f22dfa013c89524b5000e33b8002800b07e468e4003817a0f340018027008a064c85c80bd000a000c05c8027002e043c06f853f008a0a0439c85dd23da46148de80770e0e45442e7947f0356039c2dc86230c0a214c7ce87a32d650116013844b000a01140238003004e42e429f84850172005c087867f01be18ec8348023049a47b457291850cfa014422e818f237a0f0c06882810bbe06b402b814d0a9e04bc81a405188ba14fc24291bd08962b9406880551e62153c02840df8202009e33e80bd0e7219fc05c8003008e011400290b90e0e037c1408017021e04840138c23175a307c0758be88243005c5d38bfb17c603ac5ff4027802e001402380030cfe009c61583f317d5009e00280bd002e000c05c810f008e19fc85c8045050214fc30d88b117de048442d84dd0c6a0fbc106802708e90486821968717e503ae0a6823309b23decba98fe081bf000c1408047000619fc614867f0172011400280df0b0e15fc5178a2914562e8451940df8982037c05c94c5267e001429f90b9008e000c33f8b2502ca2c4412784450842005c02280bd079a0bba06fc0050a7e02f485c8047000619fc59281651622093c22280df008902e605c92da804f009c620824e817342e405e80b90e7219dca61824d040a399205cc0bd08ae02e485c80050a7e265c022843f01bf0f3449440b981be02e431e924c81bf4b6c05e8061044a07f40ff87391cc902e605c83c6804f1c1c32f802681a32b947a3854f1f7d02e62e585110166011c0a78534816716e46a495b90a6d0156091865d046605347ab8f531ea23af49558f548007172433e80550006005a02ac1d9017a0f3485c80050a7e265c33b8045227e0de4686888f049a24a406897da800702f485c80050a7e265c33b87070006009c02a80d1087213ac30b4055808a02f401286d120d60642013c24f01ce5c42001c1db03b202f41e690b9000a14fc4cb8677008e011400191bd0b6602d410b892880074b4433b80bd2172000c1a081d9079a001429f8997008e011402a8cc3125201dc01386bb01662ecc5d68ba5175e2e9c03f8bb681670534028865d16be08cc7ad4055a17202f41e4844103a60f3433b80470da246ec9cc84610cfe481c374829d0d760b72028ceed04a63ba2013cf05024619749f582330f95000e0ec80bd079a42e4002853f132e19dc023804501724b4411080031e0a048c32e93eb029a08cc3e5816f1e8d000ebc3814d0306000c0138eed0b060a3459d4047808a001429f80bd2172005c55480470ba6059c4cb805103b202cc8de80552f26037c33e86772ac213c42ee83cd06de1aecba380eb292e5e1c7c197dc81d70484782816b16be3d22059c051017a005c85c80050a7e011c4cb83c918aa076c1e680451552059c0c8975503b219dc075824d08d6008c059866680a32aa40238051029604f2028c1d9008f014489f8051008e050c0c9c1c12f59050e02891bd008e001429f85db035606ec2dd81010c76) (ReplayFast.packedGroup 6 0xf341e592c282bf1c24383822103510056384801504420634b1e8ef300421c1c38583571b3624c40ca807917f2163c6f7845f05020b2c0828918802b14fc383801506ae44fc22f814c802b0a4c25380e5010e10d4010830505fe2474322853f0e821c2437986f10e0e1c2c39f86f506ae005c6f48d37050610ac40387ab079637940af8d7d1f4252240b487690f16131c00a80470f6656a488682c882bf0a0c0c7874124d2057c3e28d91021606ac91482971b890a4e010891d0e0e24541ab81cf05071d0438487070e161cfc09e8282831b19d40434021831a0a4c14d83090e7e0a643838353010e1bcc37886f5059a55f44c487b32f6e46cc2bd802102bd0636149829b06123184043870706a637943a086f30e7e0374580818d2eaa5454bdb429b85321c1c1a987090442366c63481c5293a06b41c78de4853338ac62d42938de21bdc383828f059a0b2c99c428f986a0c2485340878e121c1c0438680850f1c243858a41021e27c213bc45908a6111c6f48ded22e6379a043c277020614fc37887070dea117c2258577010e05341e6835a850b24c46b042839c76011a13bc27705061c1c184870904424e841ad8931020a1bc437b9335068a0372141c30904ee0a0413b86f10dee0a0c1e5834485070c24181938085031c1c384822106ae34dc6cd800b1262095403c8ad884f334c469e86491a8d09de13b93910596093c2cf857d061209e436c8283088e0a02141c70906720cfc2ad8d9b1be637946f8874703590a06a4485dd13020a9213cc3090e121c1c49893a1079a366a13bc2cb0612092c0118033270214fc385813f029909d60958a9884df0c7cb4f8178840308047dd42698d4621d445a8a2284c703bc14682f684bf0e0c567425b854a2ab4ab9832f0459090e09e8adf002e0edc5b840b5804602d406c423f85aa416436242318d9605f607b84ad02f9070e39595b307524c1cbe090950385086e596821b0c1108b63b38bba84532a7c7ef40c3886259cc5f2409181221ccc38883bb185e08a40618c9f0062143c1dd83b502b61c2c4d98fde818708a401883bb046208fc11686252aea030a11fc22900621cdc1dd8591047e27fc0878a48847f19c4118c7370e661c441dd8230845308a41dd87330e221cdc51d8cdc846334242c88a4a845b34140878b8884531cdc1dd8354832f1a5cb5e410d832e520a044c0890219089e044874e8447022487642178112178a0a3c089028d0826044871e801f022400742078112343a102c08930e107fe044891283fb02248be41f381125c9a0edc08911ad074e0449428834302249bc419f811246220cbc0890ea9064e0448750832302243c740cb8112032a0c1c08910b10606044880882fb02243c6401b8112006a08fc0890fc1008608e811f0a7e044c0be855b004105f632a814d829a37ba010c11b006a53ec08f95df086a056c044811f023a042c010803308be1ad432a800b1bd237b469b8deb24e6366c07a9830817f133c05f40bd993e02f2004c3070012234434a929909e62b220b3d7bf1ad9053e0a78287051a370a0a7cd97050636620a6d7bf1acd052e0de892482870ce463d413b89822d6209ccd711a5205b46af4133956e2ad43518ab8824b136411f41218c3e1a84ac440e1814e09dc13c80e729b1034e053827704f2034cb1c40c5a8fa32d43a440ab98ca2122047c06b00ce097a044c089011e534a048c1150e6d023e44e80c5011e02ac4a8408f913a21cc33d8091011e273c346861f2b91031644e817910e65342055c87329a9022e09e870b2ef502260458933018a25ac0458125011102363938a688113022449983811235022604680ab030e3b2473d94052c6a0c2c73d808922a2061c76482932b525a142e7818722a2331c2e0933f0e060ac44618372815724cc1bd892a811b0f7409981430162173c0a5808d134a04ec09981430162173c0a5808d13a602ac04880e1139e17749d8867712ad02362e780ab01620234048808f024224cc0a681391f223e247c782d3255a3b740728a2c8273136409c414d8162053426c89b1071a26320a6c707011a023c7c4829f1f25052e71c8b252dad04862e7808901c230c44fa85dd00aa1474b06814b133a268c09089a6829725c4048808f029626b44bb871b071e55420a5d2930242206caa389848287173c09980ab01620244047899f138a271c0a1814b01c227d44e185b70d461a2cb06887712fe22dcad54143933e02242e2851f0a3a01540a1414b933e050e1bd8bc082770dec4cc413986f62632099c1a10e0e0a4c3a2408b811625ac097c5ab00050496149955c811725ac00b80030e0e04941498f930502168c473808d011604ac0cb87b7105e4be44a14125927a0a4c4854123876e005a090c0910116023c958928a821f0e1413e8631021e2a2c1dd889d10ba525c0c5410f84fa029c08783bb113a0df442e85c31599043e13e80a704fa3f7a075cd6f1aca1b246ba40df875e0ec2062c38311cd02be05780310b36143c2b492d0815f0314057803101be1a54892924d06ae21ea06fc0af00ae104434040d9a2c20ac2062c36d0189034625484e2818b015c20880d127461a5405780310826100c2cd850f01b2037c10482e1026a2f7c46d826f00aa0efc06282c281bf02bcac980d980620372068c0af00ae10441f7921f00620a9406880dd1849))))) (q (q (q (ReplayFast.packedGroup 6 0x4545c34193800e36646ca8d9704ae4402064cdd91b5e375c1e98255019100ae00a8097010e091c222844f008e00ac0aec10711a100ae16b844f000e1cfc155802b0eda06c43a087090e0e1cfc0df88bd1262057401640bf84b23bda015c0070e7e0aac16b844f100a064c0158dc71b9252d466683d32ece14fc6e784271b96073425c80990dd202fc6e841939b42367cbb38ccd1b4636a404c884880572014033800703da00ac6ec8dd707a652d40c9853f0a8e042c6bd833f30d100ae384870704b203cc15a827f01021dd43f382f7078600aa123c6450099021e3838709010e19143404087888a34f42278d3b002a34bc6a180071a6a025c38486f30de21c1c0438d312a660b6c12382532901091ea5a9767199a5f1469f8d4509fe07344b04087802a34bc04b80070e121c1c39f824709e234dc03883350556021c1a94247812e1c1c38486811a861bd4a8781851f42457469b41a9800e3764bea8db6812f11640268645002a001c383870b088a025c6cc8d2f1b4236746d380f300ce113c15c80471b3e0f4c08d8da903621db44029767296a109c6d1853f0a8e12e46bb8dab0cb2365412b81a90a060ca427891448363001c6cc80f30e0e61f48b78d9502da366c1ab83391aed046e0dc84b7031a333204bc445009a191400386f10dea0a2404b8d351a7234f4227806d1a760f4c0d882531a6219646a384b9084e446c08d8d450ae206e43a3950f0bfe17b20d8c097089e34ec02684451a7a001c69a82890c8a06c469897d50f92203c66694b5052e35120d8cd3d089e34ec1e9806d1a72191437886f50cb2351c25c84272236046c6a285710e8e1504591411b800e34d437a84c102364cec693860f038222f4a878185048e15a208dc4c10e821c2c39f81b5036234ac69681070c1e046c2dd8505030a5aac2514097888a0134322800700820a0c6ec8df704b203cc15c80810eda43ccbea8db70cb238441c582771b92383c04b82d110910a0e2278041009a11141448645000e0a3c6fa8dd70572096407980810eda201487982831c0e5f546da86591c1243f414bc60f2f890a0e0dc8282851f191400383d3051e375414982551ba636bc32c8de3052e06ac0378d6530525efc30785411bc10a5e16384b9000e088c7e581b502de35ec6b2811323950a4e0208645000e020c3b6880521e6109c06484b91b5e19646f14083800e020404181ab02de01bc6b2428f87a6010432284d30e0e1c2c12c80f315be02043b68805199a109c21484b90a8a424c3908b30851319140038d431bbe3834227804104b203cc702808107a61db440290f3084e12e471086591b7a03260f580c8850712dc0fe4281af7e35920edc1db1bc509de0dc84bb03f9091669d8d3d1a5e5e3c69841db800e375c6ec8d992f1e36ba0d5c00701e603b46a8404d8e121c1c3404047804234ec0268d2e802b011c22280150355052e00387090e7e07e419c9755015738dc1104015802a1c24383870b08b24e7ca6286810c8a02ac0a2835706b64cfc194814b0de21bdc1e48ef11091052e0a297bb029604e43c48d72829705a43c4951b1c3d02ae384870b087a1c1c38480150d0219140558d6b1abe010c1ab80071aca0ca419c81a91ac502ae3838709002a1a04a628221273e116400387410de61bc439f86f506ae076c19c866b037a052c0b082ad2bbe183c0558e390336450a0edc7070e161bd47d08d891b02148c0b78115146106ae3848d3d08b253146a181ab1a56073c69497bf0a7e1504bde8d44839f1c24385843c83571c2438585472f7e10f46944015802a379c023c061000e1c24385873f04421b44939841f0922036200ac0070e121bcc37887070e161b446e98d3700861a0422284590c8a37a46f78015001619ac12b987d227a1db425888051bd652d429f850309e2425a00ac0071ba603cc3a0873f239200546f98047097205bc7e541a984ae0adcc25987c810f13d44984021808601046cf4007923a001a00ac05d2385001e00382df0e821bc437b87070e161cfc010813d035200541e683cb0506011c1a283471d760a2404382cb02c200cc1258675035644e49cd83308353041414c81dc81e30104223845908a6183413b8de91bda379c6f8854f01ea0f4c6be81db021653d2010c0210352063c08280070e0e0a641ad982103ca1e6c6f980f11aa621bc9d081ab1bde111c22c8de91bda03d4162800b05960a3a078c70706b603c46f781ab8356005a078c5ff088e1164229860d170a37b40788de683571d0439f816d02de35f435e80468043001c383870b079a00820d4c0070e0e1c2c22b845f089611748de801703520f345a08dee83531c1c1ad983730725f5c6f741958e122b62043c70b027a1d04383873f008e34dc75d8103210646f431d845d094a0e22010c1d916820d7a00ac0e501c61bc437b83cd079641ec0e783470505001e01086f10dee00540038087079a0d120c6c80f0321057618e80ce810f0f2c0104007802a008437b818d010e197c00a853f0e121c2c39f833902b637a40ae8d9b000e470c110933f1aa6018413e814d1bce11648468dec82bb083400a833f00420ce408280870cbe37a432c8df31bca056c0ae8017048a0b2c19483c30c8a14fc383870b0e7e19d487e8311101627e448a87f5129e41e454284c51be2033c2ad8def06ce29343518ce0831b) (q (ReplayFast.packedGroup 6 0x1db487997d306b6002a04dc70b010200fc09f9834812f01c439f80070e12020c1108e3703d20ab40438adf009a191401380151a8234c436497d31a8e1f2432b880f012d021e038804d004e005400387090e7e01ec11082ad010e026c6a08d311a6e34cc15b80f70e12088413e86450e0e60841ab83c306524fd43e487c3101e1f9417d86c91a8e195c04b409b8e7e001c38482211c6e07a401182ad0da2531432287070e16019cbf582571b76002c6d6809b087a0d6c6b1816f02d236f46bc8453088e0f248b18db51b6e36cc6df84ab045606e4734409b856a09f432287090e0e1c2c04d8db52f8e1db43bb87d3100a20a4133822b1b6e195c21a84471b8236f436494f921aa04546728d1b164233f204dc7090e1610fcbe793991b6e36e4058918d0282203c0518d62810f01c439f80070e12009c03d82211c6e07a401182ad0da253140268645002a1c2c6ee8d351b8636bc6e997eb0136375cbfc84532f9e4e646ef8ddb0162021c8c68141101e3594051c77715e5026e32280070e0e010c04d8dd904562034870835706524fd204dc2bd0e12088413e8645000e1c1c32b84471bc6377c257808722de1db43e990f3069e451c9fa8397065237541e48352810f001c384870b02de10f46b24071802a001c384870700e208840fd915504fa49cc01d806100ba021c6ee8d351aa2375c6b297eb24b611e410a983d1bb205bc2238dde810f021c03881fb24e60174030803b0e12088413e9155009a009c00a80070e0e0fa404d82571b7635346da8d6324b611e43c18215307a20a46db816f29f2195c2238e208137001c00a807122aa0fa40fd927300c200ec384822104fa01343838d411a4e34ec92d84790f0608544148d3d29f2195c6a3408780e2455400a81fb24e6018402e803b0e12088413e804d004e001c3838adf010e0fa404d8d411a4e34ec364925b08f2351c10a86571a79026e04d8dbb1ab60adc04082730eea1f9ca37409b8c8a1b2404d8db51c12130c32b8dfe81371914120876d0ede20143bd822b24b6357432b8d56810f001c6ee8d351aa2375c07c824080e3001c0418d99004e36bc69a80152fd601ec038827d0db61dbc3dc93768107009c03d8adf009a191400a80070e7e020c0438d411a621b24bea8d470f9201c432b880f0562025e69e97670456489a043c04d004e01ec56f80830c8a0054003873f2fd6021c6dd86c91b8201c432b82b11b6e1b6c3b68805231a08ac6dc97cf1b69021e026802700f62b7c04180410c8a211cbea40838c8a009c00a8d2f1b2a369426186c91b42195c6d5407b810601ec69782571b2901ee12c807a8107001c69a8d9904aa36ba038c04d0c8a1c243838071004e00540038adf010634d46cc8daf2fd608f436d89310e2a1db447d90f32825020e32286c9010634bc6ca8dab0986195c6d0408381ee1c243838931035a411c5b482b9095a06e40e98d3100820812038c027002a001c6a08dbb1bba3694bf582570cca5f52013c7090e0e009c3404029800e1c2439f81f90155009e01380150e0e020c32f8029004e005403886590e0e1c2401683c3044219142298087012e1b246d58e2104b20104498809b1c2216049a2409b8e162b4a04bc6f10e0e1bd456f82591b36369c04b857706720d5a04bc7070e1627a2043ce1d1c16369415d8259008202fc3b68775100a1f9cbb382631c265f3c6ad40718e12197c0148221004e191400a8659010e01c47054087808e191404b8e111c1236ac11591ad017d00a601380150e0e00a4041cd410cb2021c6a34029804e005438480670052382c32c8e110d922b7c12c8de91b42020c00290f9029637fc6ab8df71b0611e40da81fe8053196413e80270c8a0054384802900e2026c70480430456201c407877b0eee496c05f8d5d000a36aa04dc027012f1c1c043c6c9067501c600397eb0e0e387470182bb044637b41ab8335067237ec0da8d868053001c39f808305620aacbe780291b4a384c020908b017d00a60148dab1c2e010405f91ad231900a6baa82bb0d922b7c12c8da31b361d7c03883391b3a06d46bb40278c8a0054003873f1bba34d432f865901ea37646f18027012e354401482ab2eaa374c03883391baa35ec16381b504461d7c0438dd68053001c00a86451a6a197c6ec86591bc6377404b8d5101ea009c6cc8fff0e121c1c0168931019e06b46e984710136028c6eb97cf1bb6463484a88071b86447c01440a380ce03d400387070456446c41383570f260cd419c86af1baa35ec0da81808137001c69a8041002a37746ec80f50c8a026c2298dd707a608ac403880f0ffe1ddc1fe82110101026e00a80071bba34d46ec87090c8a11846ef97cf1bb646341eb88070526204c42597ff08cd025e0038ddd01ea009c6cc80410e821c24383873f01360ac40168931019e11c425284531bbe0a44051983d0efa162408b4027800e1c243838083238600141108dd70076354413e8026810f5f3c6ed408380c2470a015c007029e35446a5827f1a9d005622c86f30de21bdc37a8015097a13045894015802a1c24383802b1b4e111414486808057021c04b8015000e091c222844f008e00ac0ae80c90eda020c6cc987d1b29020e00380bf1b5e095404140c9800e1cfc155880521e6064c06487070e160964bea81a91b6a36b4a5a8ccd04fe14fc6df879f0c1e) (ReplayFast.packedGroup 6 0x1cbf5807b01021ddc41480150d8e01bc91a8dbb1b4a0a2c8254087813a3612038c0150d8e381470c92351c29009e0078015000e1cfc0e5856b004e1b941a58082804f003c2b581cb002a001c39f84fd1df1008619b8356801f003c22c800f002a13f437886f5010e15c4a87800f002a1b5c70f80871c1a12dc0108dfd0372001c6ef82b9004e03cc033800f002a1b1c7108675042e025c32480431b7a07f49c980290099008637a86f1010e15c4007801509fa01c40138067000e008436b950f1c3e377c7068e21097603cc15d80a31b12153c0db818d2439028e3a086f5066e4c6c2e040218dea1bc40438571002a003c0108097889e3812043c445001d01c600a800f00e2021c0de810709fa0792043c4ed09fa001c08383cf03921d04378870b0dea077c9d780df132e1164222857080fb03cc03e40718de21bd404380710ae9021e00780150042005400787070e1620646f74027801e005437886f5004e021c6a185750041021e00780150e0e1c2c40c802700e3003c2219488804f003c013806988b2350a013c0071a6a0054383870b0e7e008429f97bf1a52044cb55933f1a4e0ac4697828d09fa2dd2010c7070e1613f411b400f80e234dc038800f00d234ac0108d430abe34f40368d411a8a12b4013853f0e0e021c69d8ea322360d5c19b8339012e34e2043c02100e2114c6a14071801e008400a80070e7e1b94bf58071010e001c38380a3088e10fc6ef8e1f1bde381425683570286010c19b8dbd015637f2051c53f000e1bc437a857108a6028c6f48de71ba60f4c021856f04b2095c6cd91c90015028e003870706ae0cdc19c80a31bfe375c7038df51b6a12ac15c81b904ae0822051c0070086028c7078dd91bee36dc25680ab83720ae412b81fc8147010c033800709563a8c1e9911b0ade026c04b8de104ae36fa04dc0071b66095c6ea4097800e06e40d08181057236ba043c0072fd614fc3838e191c3637b42af8e0b096e114c1ab8e03066e0ce490e8dfb1b76446c0d040718de21bd42bd400f80d200843a086f5001e3624b6685c0801f001c03897eb00ce005403486c70e0e1c2c2d685ff010e35f46bd8d871b160d6c25683c909c635fc41182b9001d021e383870b0b5a005400386750e7e1b9438489970d7a53d41948033298a574c03d8017010e0edc0ec835b274203c40054087800e35846b282cf1ac501c600a800700d2008436387070e1634d46a08d451a56350c01384ad088e34f403685ad2d9a34dc2ff8d2d0836138c0d98d3910460ae40c1406f802a1b1c0038ddd1a6a0a8c6ed4069828a1bc437a857b00420054003873f0dca1a7c384806f041a08848e4806900e21c1c3848cf30e821bd467c9761189901c638381450d3e001c38486f10dee01c467a90cf070e0d341d980dc80e3051434f8071219e139404880070e7e228cb7d8cfa80e31bc437b8387069a1392034c007002a1cfc372870900de1b44041822104fa4724010869f0d8e1c1c38580691c3635146f08e0f1b7e0adc255825709861fa40388647032a22c458c40718e121c2c3898731113a21745b48b1b0f5a2c9a034c069036e153c0384083899a483a038c0150d8e001c7058dd91a7a36dc01384ad056e095c08f406f80420054003873f0dca1a7c384870700de01c403d8659272636341558083126206b4a42854f1bb2096469e40839b52153c6d040718e0e2b84003873f0dca1a7c33a81950e16308439888a310da01c458a8b1b0c3652142a7864a80e3001c33a8c210e622274416873f0dca1a7c0ca874114d601c41c4896f002e4f0452e4071800e1cfc372869f0e0e01c40878ac102e62c24b128b0e80e31c1c45481d9088e0d6cc16406f802a19d456a8007002a01a4010873f0dca01ec9c98d8d05560134229806f1a5e36946d48d991b2e36846cf97eb036e12b4576911b1d4501be384844c809b001c0ac40218afa1bc437a8021028a15d438587410c2e1c1c11b4027800e0132010c007004e0084026d7eb01ee34d2013c7410afa185c00a8d87004e60a46b7402782261c2cac580070e821c24383870b0e7e4cfcb558ded1b4a4f54158835b019e24c2010c57d0e1600846a280271a5612b4300804d1a52044cac5813d2d5634ec0c780cd1a4d0136bdf85230a8234ec21f8d3c80430054037804d104e1dc43e187410afa185c00386f10e0e1c2c37a82370a7e15d42b897bf0042374c0a697c902264cfc02180bf1b35008600a80070e7e1b94383835702860ca401081cf1aca198c6b14021802a1b1c03d80210ead01be00387410afa185c39f86e50de21c1c38586f51bc2362c11b8df10a7e15c41ab97bf02860ca40ad8d731b7e4cfc1678da8809b1804256919f00290086010803f007a01042298d6100de352a013cd431a821c2c6a290750c022fda00ac027002a001c026864500e2021c0418d351b8636bcbf5910121e61db400387090e161b6c0408d99007600fca62813f1ac9020e0438071009a19140138015000e1c2439f80830442531413e8e37004607a404b97eb014636ec15b97d30f8643cc3f2876d05ee0f0c04d40a3800e5fac39f8709044238dc0f4802304fa531456f86450e16028c1e180ab010200fc09f8d6301d6130c32b8d6c81571db43ba90f30fce5f4c17b82b51b59028e383873f000e1c241108e3703d2008ca6286450136))) (q (ReplayFast.packedGroup 6 0x47548e381df2baa0acc16e86d12b52038403d804704fa01848e28184808700ec013800f002a1d0426786d715464752020c6f700760dcc00387070766020a015c08700761d0437a85c5002a001c39f86e5004e00a433a823f08c61a7c007870900860104306846107de5f3c20782ad0ea601ec0158ac3279e2b12021c00f002a001c39f86e5099e51fa020c00f002a001c39f86e5004e133c01d86f506264e14230403b801e16ec0078029004e177400a80070e7e0124034803b00f6011c02e86e52fd6118434f80810eee20a4037827d0086010404a853f0a9a01c46d04095801e1834383870b0b59010e021801500ba1cfc00386e5001e133c16a81c71179017600a804300d200ec023802900f6012400781c7012a009c36380070a0213f4279813b0dae0accb6a853f00ba025c13e91c503b5025e06994b280bb00a403d8027002a1b1c00381ab008215346ec8da1012e355a01dc0150086012400781c700521b1c003870922aa08843a9827d0076017404c84fd08b25b5429f8061209636f4bdf8d628133003c00a80070e7e1b94267918680d3010c00a8675001e001c39f8068808300a403d80150d8e001c6ed8db91b46356415b8041012f0a348e240498086005433a800f000e1cfc0248069889e01a43724049802a009c01486751a7e003c69d804900f609146a38069899e46fa024c015004e34f40038d350e121c1c8aa82211a4e1d4c13e80ef009249c423b805d0efa085469488011a8240e40344043801e005433a80070e821c2437b873f0dea025c34f86bf06e2010c04c8221298a0ab40cd8eb48133003c2ee80070e7e34bc155807080c3001c1408dde8087010c00a8675001e025c35f80610dee00a403d80070e7e0aac76f40618dee0dc400387410e121c2c37a80610da20884a628753273202c475a404380ce1bdc00a8027005219d400780970d7e0dc434f81c70d8e001c02180992fd6118405580bf1b6e36d46dd8db31b7212ac15c8473033e06d436a8d78817f003c2ee80150d8e1c2412b82b7209661f413e877504421f9c17e83c300e24e82055c02708c200540148675001e025c35f86c7000e37746ec8dd71baa370c6ed8daf09560af4239819f036a1b546bd4099802a1b5c04b4043807e010c01e8d6b27e6355204bc00f038e025400a8029000e1cfc372850102760b7400a80070e7e1b9427e800f08b200a401386f10dea5b5429f8577012e027404c8dc31ba236b4051c4b916ad026600a80070e7e1b942278029013238046ed8e171b72095cbc5409d804e38340b3915d1bd1026600a80070e7e1b94227802907ae48ec403880f10261ddc4558de31c123704021987c812f00a40138d3d1a7e34cc6a382790d0611a203ec741012a026406b91d4805300a400a807d004e1bc437a8087012e19d412680332a85025e22c807c810f005427e804f001d020e38487071c5900a600a807d09fa003c33a845900525b5407180828053001c39f80150cea4e4c01482ab00fa116427e80270de21bd42bb83391bde0a1c0af4083802a01f427984fd0a02003c26080270e821bc437a824b27ca00dc0e595d50aee392a03ec027001e177400a86c7000e1c24385873f0dca19d48e4869f2ba6437c9c982ab004600dc0f480711a5e36946cc8da126ea365c6cd806709560ad419c83351aee36740da8aed033e446c3b88471083e011c6cf981d1d460f4c0a340718e121c1c04e4027801e177400a80070e121c1c39f80270cea1114372869f00e247249c980a31a5d01c6038802730420f2469b4071801e070400a80070e7e111437286750de21bdc038834d0ad60d2cc4e4071804e001c38383b33055009e2228026809b0d4c6f24027802a1b1c003873f0dca5fac33a8447087e009c7028ddf1c32010c0388da7009a02fc15187751c2a1f9c14a823f1b9901c60038ddf002a19d436387090e7e08844a9827d209636f2013c0710a7e001c00a843f0e121c2cbdf807d004e00ec02180470ea635ac11094c5019252b2013c07d00e214fcbdf8007002a10fc22386752fd61cfc01387090e16020c3b68797012e0884a62895304fa021c05594ad019201743a940c981625732055c0150d8e001c09c8d651ade3cd46b1409780fa0054003873f0dca1a7c33a800f0bba1c243838097047e028e155809d92622da40d6409780fa01c429f8027001e35dc0b68b7d0b76363a041c0070e121c2c8b7816d027235ec21e80bf036101f6038853f087e111c01380832f7e001cbf587090e1601f44138771012e45bc0408139087a01ea04bc015012e011a041c007002a1cfc88986e480fb001c00a97eb0d8e1c2403e822104fa025c0438083002a1b1c0038ddd246a376a043c0150d8e001c04340978e7e1d0424d97bf000e1c2401d80430ea611fc6b5406f802a1b1c003806f010f375c8258db480df001cbf580150d8e01bc041d04b1b7248d46dd407d800e5fac023807b00fa01bc04b807b01021dd43f3876d21e61e5c00a86c71b0a368c6dc816d16fa0b3c43f926d193a364c1948dcb1bf20f0c98c407d800e011c03d80150d8e375c6da8d81056e412c0b6838100f901c60038015087e111c33a97eb0e7e1b9401387090e0e1c2c0418d8d2e8e1b44023807b01021ddc41480710a06001cbf5804700f602043bb882900e2005436385ff010e025c0688e02812f) (q (ReplayFast.packedGroup 6 0x43ac57190b711461d9403d8ad1017a2b7c26c96290ce22b6a05ecf6714a600e473a407b9ece294c7238e74804f01ec5298f67017219ec013825f00f6294a013cadf004e4c1c13080bd017e0f0c01380911136410c4518765070a23c4571817915a6005c2c78226817f2b7c05c807b004e02444518765113a21cc4168a6114b6297452c97a10e5258c434586eb14ae11cc091852a817b02e403d80bd019e046415240bd8e520a9205cc07915b101ee03c8ad915ae076433d8adf004e594413e807b004e024444d904315c605e438792e3078a5a5203dc0911136410c451876511fa2c1c582870f2c664b8cb4a963103720ae40f9402781ba0a940c4807915b219ec56f8acb15c623c41e1827d004e05e203cc07b0a221394048889d10ba01ec05c80bd071201e409b940c80f301ec03c8031017202f41c480c7017e04d4496930b018102fe03d80b9017a0e240638135125a01e401880bf0122229442b889b2086228c3b2930b054a03241bd8bd302f202e4ab780c31d5a2ac433a95c481932efc95e956e818f01ec05c80bd0712024444e885d026e5bb203dc4e5017201ec04880c7017e032444f822d063e05e407e8bf30e1e09a2064c091113a21741fa83f10dce04c2063c0c701722f8a063c07b17fe031c064817901222274439815718050326063807b0122228c3b2957317fe07645fb84d11805031e05c8091113a21741c4820d031501ee05e807901720e2403d80b9071202fc048863104b60c7c13582a502f2031c197831f0122227443981f505820e1c86e8bf4818f229442b889d10e62f8c1ca82c117c902fe05c80cf017b0834048899b113902e6024807881630e4c1ce8bb880f305e405c80b100f2024444e885d124e083406786930152020453140b9816201e4048889b20862274439885d06520f0c05c80bd02f21874493820d019e5b3c38786a30ed617ac971947d0bba06e40fb84630eba141cbd540bd817202c403c8091113a21745488927172902e605c80fd016201e4048889d10ba062c11a96ce817302c403c809111461d9407e969d0162043c0ec8f5881631394a6f80b12cca3144048889d10ba4eb427397f72bcd02c6a6f8c51005a403c2d280b12caa02e418f81d6817302c43978aa106b2332445d86b28163537c9778c50808b1a5430580450e3902b62d18002815702ac6378cbf0e2a09c42c88a4881572ba45f4402b97d23ddc048889b2086228c3b283290156323c4ca86a30e1e58c4b4a8b690e9617941e282b9005502ae01886cf06fe2a0405582df2d2a309a055c0ab09a6031c61340ab81621a6c06c82b1015a53142a840a599e6321465d811519ea1a8c9cd80c7290a0b7c26985dd06fa0dfc5bf8a8f154d028e6118bff01462264aa940a38822028c1d497c12079028e05187d7014a4c1c1d493930822055437c8a24814b19f49128c49002210447b482a68147489418f821b264502764fd824281371b2466f409990e6217430e831b27b5001e00383e6812f001c4ea4095800e4ada043c00727f1020e0038ca48103001c7c9407d800e152a03dc0070fd901d6003927c80e3001c1f0406f800e4f72034c007143d0186003874c80bb001ca1d404d800e5252022c00720bd00b6668802c8083001c41d402d80ba19d402e86711e96018497085a5002e013490f802d008201bc5cb8b9b00d20e140228b9f02922e1a034cb9b172e29c4099887914bd010602e86711e964b842d28061002e15f4026921f09ca1cdc44d88a52086215c555804100d218ac557406f9a3634646818cf30292347a034c04115560e143528b8a80c3001cc0492e10b4a029c02e8671009a01d42728f7680bb4b842eb845900ba3a7c0cb868080bb4b8422c805d091e242a02ec5d7043e428c340404d9e96001c205921f127e0e942888cd12b46013433883ed182e00b402e89e514c5017618f81c2809b001c2eb91e12b4633443404049800e42b2023c0070e89010e1148a632ab64c5c669404180f21cbc5538385008900ee00398088073001c34a8f9280570e8c3fb817c80530b7c26985dd151d009e1dd889b2086228c3b2870f25c65a54b18968f07420e7c0f940218ba202f4b154015800e413a007c3290171001e00787090e7e001c029822124e607ec57d4007801e117c01080072f7e14fc01380150e0e1c2c75d82370e0e07641ad4007804e003c00387090e0e1cfc6d38931237a0ac2010c00f227e1cfc00380210562009c38487070509009e00a800f0202001c3a087090e0e1cfc1d591bd0c760d6c7f184f4804346f40074015802a37b4007844b08be115c6f48def1bce005c95591bd1aa5005622e800f807200ac0138015000e1bc4383873f0dea003c37284590aee00840038d371ba61bc401580270dea0054003873f0dca11642bb80390a7e00a404e8df30146002a007c00f0072005433a86be807300e401580290dee1c1c01d817b009900ee00380391baa00a46d982b71a7203cc04d80150d8e1c2438583c305fa1f943b8987d0db600fc6ce843d1ad100e601c802b014a005201cc015005600ec01386f30de200a433a800f000e1d0438486f70e7e01041a681cb0ab6056c0218afd09e6128420784010dca00e426791d52f9e08fc3a9820a808700ac007855b0396005429f803b00521b1c00387410e121c2c39f80430dca1304280844f00fa) (ReplayFast.packedGroup 6 0x1a5400484f30dca19d48df867b0cea00242798061060e1a5437296271d260ab402c86d1123e02ea004c04500724a6428084ed23820c1c34a81f10012057403882ac8073011434a830722424a64276850106ae4704183869501be00e466281df18ca06ec05a9418808b031c1e48695060e1a7c33d8001008e011443d80711fd2330c1308152818f19d4a0181f10d2a0c1c33a80c701ce0394023804503be011c038819d1fd20364b35827a818f0c1c34a8039237e3312000c0011849030e0008c2c818300045ef40bf8002276205ec00129b902ee000950481730004bf840ab800257e2052c0012b25028e00094aa812300044b340858002303a03dc00117e101e60008bb480d700046004043800230ea015c001151100a60008ae0804f00042739623184900460008c3b046a0cea007d755049a225cb36400d801a2e3c1788b6e801b0ba41758cb28003004400089d7002200340078228802301ec0218001004e00a4008802b0cf631d444d80851726410c0358c45171d01aebff86a316c20f645a8402b802200ac01480011c8e17da008c02b0052010c0008027002219ec723952f00d65422008d65b0cf631d4451889b10da1fac03c80a3002202445aa89e11739028e5ca8b9916a63a1c5b1407980f20df464b96a1193101e663a88a310da596c0088f2706fa01e2015c043001e0004013867b005502465b389ef169901e64f78c9a80571cbc63a88a30eca00aa014c00f0e5e000433d8c7511461d940218027005200ae0bc833b00d64062014c72f000200ac33d8c7511461d940218029004e05e419d806b185e58c4269980b080e1034872406ba22e219c5db402b8086003c01380a70056596c669955b1e3e0046008911714dd010e00780290002009c03c872f01222274451889b114a1d9482187a5005601ac052831f260e098433886bb272602ac09e8e6d17ee31f478b80430146005c366859104ae05d2021c873008502ae01480a5260e0c7c7d1806b0056003c000939301564a9c1c440ab8e5e0984736813d0122226c821889d10e607ec021821d015602ec66b40ab8e5e0c5c09e86bb022a16b479d897b182102960138001005601ac397833b02f205dc88b86710bed01ae007802b0002009c03582290e5e0cec0bc97ff222e19c45a1406b9c8e19c4152809111461d94397833b02f2020c0358bf281071014b39928080f719c4000406ba22e2faa014c029005719ec00040298002009c01480fd07f619c4aa69537222e566a014c00f201d00463508e78801f000400780110c7a0252007c7290001003600692a7000100362e580012ff60034000867b004e19c40bc80db222e334a006c00d00020044288930b0c8201a2006c0010022583c28885cb08224a0c29d4001800200a403c910e800303040bc872f001a0cec015835d0776226c82188a30eca1c3c13e8029004e1cbcb1996952c621a8c97183db05e60b9425681b900020e8c1948f79001d00061dd88a30f9e01e4000402b805200aa006c00d00bb011402e400d80f2304c014800d005701e4a86400d80520034015806b00f601e44ee407b863e1a541dd88a510ae01e4ad981bb002e077c04186a52532301ca01864f00dd01ae05480dd23821a54014872f071201ac34f929909da140407f88e5058607c44be966a80d7037439788d4805700a403c8a80801b0eec44d904311461d94387827d005201e4013807b014a0ca407e86ad2c665a54b1892e32ce610c41ed85e505e60b9400688ef154e05f401587f703cd00361dd88a30f9e01e41bf83a300031fcc3fa87bb019601ac0338001001a086412e40a58e5e0cec06e80790776226c82188a30eca1c3cb1892e30156134c1c3869b0b9a2bbc250950d1166252203dc079182500a605c80292f8205e403d80b9018200a40ec83bb1136410c451876500f21cbc19d82a52ce610c401580a4805302e40ec8079221201e4014802700f602e40608cff017a322c68b80bf070e42f406387031a2633a495940bf8776226c8218079217e43742ee92af19dd00a603c80c10776226c82188a310da02e403d80270e5e173cb6880c3005231dc05f89ef191a34540ea80c7070e239485f815119e1031e0c3812d217a099402883750e061bf43808ced04924acc3c597b728fd00a61dd889b2086228c3b296332d2a58c401480aa81871c3c03c872f1a02319c97185dd070e5c7c64440c180f2309a05fc0790776226c8218c6d1d62229c2ee8cf110fa3452055c079015502f61dd889b208601e46358eb1114e3acc2ee8d1310fa33ba05cc079184e009c03d80b901fa0f6c0bc40b98e1e01ec06e80911136410c4518765065201e40138cad134232bcb4a963125c658cc17281b902fa1fdc1d1837b00f22f5a03dc07b0baa0174030807909ea5ac203dc03900f24422013cae30172009c05e827d00f619ec1dd8adf1146226c3b29043018202fc8238405018658c4b4a8601078a089c47f802d1201030e58b802d161902fe05c867b017d030605c867b16d202fe338801280f702e403d80270b1642dc451876515a219ec0bc967315bd01ee013858b216e226c82188a30eca02f413e807b017e23c40548adf02f20e0c11340bf817202f47238a52817b01ec01385ff014e31ca03dc07b005a02e433d8adf15c60eec4518765004e2b44b398adc80f701e456c80270bfe)))) (q (q (ReplayFast.packedGroup 6 0x240268e8b00721c9c33f832900ce3dac128816d204e16ac2d485a303c232e43ec968b0812068c7fa8f8b1dc2044401e8077202e19dc33e808104960f4c00580972bb20adc086807503d63ed203bc04d1d163dac0b68447204d0136004804d014e000c0048cb92e925d5c0df86770cc1013689f90cb1e463dac0b5845f204d00e6001800900ee02a40f08cb9031e02b4770809f007a1b1c33c8673049e002c0268ff5015600e2026c0030012429c0269613037a069412840399dc23fd415b8a3d04fa088401c409f800601dc05480ad1dc232e43ec8ff50156027a056c00303c2069c0d1898304a1027e004809f1ed6265c8f18f2302de168c813409f800600240f0803d01da01dc0a2816d04a2409c0cc8f8b0b46027a055c0772bb2096440f8fb4813f000c3ec8ff503c2063c5738adf05da027c3bc87a9035d02a600480a78b5600249da9027171a029c79197371ed605b489f8e8a814f05bc0b58e8b21963daa051c03701450296001954c8147236c05b40918a22172c29a803b080606640104085800657d2041c4c728fd01fe00194de8083000c1a840298012000c2d087250b92145c2f88ebe80070024020802900062f8c03f812f054a2fcc20b86770cfe2fac3548bee800701e4004808302f201fc09782a5000615f404281250cfa309a042c009010619f46114083801205e403f812f054a00a4001857d0106300c092867f17fd020e004817900fe04bc1b1407f801219fc004802900fe2fd40208be501060fd433e8c068107002409782a500fe01045f28c0d09b2000c040c0090afa114c22c903080830024040803b025e01e42858009010600a4040812f054a00ec0bc8041167601445a186a1082e2d2a020c009025e020433e803b00823ddc004812f010201040bc843706fa19dc5e24083801202040978041007601fc5df837d1679020600480810cfa002400b812f054a01fc0148c0717f22a0413a8c268103002433f800900fe00a409782a5002e02046068bff150e09d461c40818012005c014813d025e0a9403f80030afa02040418085012204ac1c284471e42028c5548b3c814704ac9e0883521661e9c2a781708123002433b812f054a01fc53e8a8317422a2a042ca53001204bc152801700fe2b5413a8ae28107002439d8002810300a46018009002e00a403f8bf5025e0a940a4817880ff02b400440298052002203dcf71205e150c81640798cfe0022038c00b00ca50d42a190e680df286c1d68c5280db1d1c7fc406b9c8a3a2402580618a8e302202bce851f6209647f740518cee0022022c67d001100c617c802781c642ea004c009017e009c00480bc8057142438c875c80431714b4285c0802322244438873208602a2000c0af0fae004400080be80231674008802106a24312010c5cb301a00c401085d90056167400894de804300c4010802b0b3a0044807402192da00acb15805f0b3a004439680310a1e4ed40108403087e06642bb915d11b23142015c031017e00c4000c0010179009e004802b0155000602280270baa0004004817f0afa061c04080510d3a015c38185c10b8a5a1401295a92ce9015e0c385d51f460dcc1bb82d303a2218c47085f30c2d01462888f7d0b8a4b9c2f99634804f0024013402b808a002401540458012029a021c37706ea0734988402b8146076401540399dc23fd41468fb4805316a4001401980da046a008c53f00310026008800906750046008804900f500463638471008a00e405d80c10022076415284d908e2010c014800100a201ac05c8057010a540403085dd1cfa118c23d882111221b2a030c95b10a2213c416981480af15fc45c4051815e021400b85871171011603d80290002010c0618045017603040ec82a509b256fc3ee85df07de02e402b8084808b010c06186a90052000403d8091008a01ac05c817900fe1f744e687af1f5e136426a84db03720afc103404580f6010c3638029000205e400880af010a1c6401c8071018601844438083054900e603d80450d8e004405780850a22010c02883ef26164b6c152857d00710146021802900021b1c00880af010a1c640378178808b00a4000804300d602e40bc8051010a1c6428480450b06005a028c07b00d600a40008179008628ec15284d90a19011630e85250dde20bc18c82688073136445c402980720cec3388028807300e40224029808a4a9c03d869902f200a4028809505490146061861f00861aa43ce808300f22224443831f2d190116953807b0086011405d80c10676076415284d90ce2030c028806b2a02076415284d900a2029430185dd1cfa118c0ec82a509b204840bc40a5854a021411b8a9a80a31aa438b80af010a177c84940098012030401cc009014a00e413280390d2a01a402881790cf6000430e804308c60dac48383eb07c617742dd93b106e60dd4a0b80c30dfa5c7403c96070e36339a054d7a1262a4b8a038d04310e20312037c61d0c664f4442d846320864ae465840618a224c2c1f784dd139a216c2ee88711962118c9e5817880bb2f4c591838f15d5016611c800a808b030400480be807306fc01c83010012013201cc009018200e400480a4807301740df800903ca501407d8695055a0da400494e9015228e47388a7700dd00260bc830700121a5427986e500c200e40728c0b099e02a41e04039860e) (q (ReplayFast.packedGroup 6 0x592002c01301b2000c98d800900f2001402980312ebe058c0b29737006a0474071811b08720dcc3618019002e509caa5811f19c5006600581ef004e03ba009c0d92e66000e0048003022e037c06181bf002e231c05d823b033200741bb4003800601e402986ba8007002402980d90006004c0378439006a009409f823b002d004e00180d501ca02f426584bf0c2e175407b4003801201e4002800b00a603640188019006e000ca13803d00d5000e02580e501aa00dc00280530006002c00c800900f21304263801304ca0302009c0770dfa0dc404a8033000a002c018829d053e27ec76a8adf0026436c5c090b11d21012e01b800500a6000cb22800900f2012c03b86fd06e20dcc13681bb0dd203a402d85b1217a011c14e80b30139016e2e49790809700dc002805300160064004807901b2013c035947f007b00c401e805b04ae01b201bc00500a6000c03c811b0242041401b403d81b200c4009807b00b900de4678036801301e402980050012046c09080e1020604b446790cb0896000c01bc371003b1bf403b400380f2002c06c803100320454077811f00e208cc02285dd000603c200cc0d91eca5c6c8038061201100260048015001217fc22e803308ae112c8dd827d237a3b544d482a921a2185c080801d009600648658036803300cc002800b006200f417c90331322137c00c8822807b00c4136803c8097045c675401981120e4c1d080ca801346f40298005001601e4004806301b2112c00c84630096117422b91bb1352020c98d85c48107036400c8463132202fc03c80530d7603640278b810a8e2f92004c45708ba46ec8de89a90011012e37d8076806f40248038edb200a43c47b240098d361292002c053000a00dc08c809301b200c41268897027a5cd4ba780230146012c00480ec809700c44bd901c801300c44bd80d9201a033c7b84005806e0464025975500120014b9c404b859653240538122806f04640298340806300c40298ae3023253240058037185d00c60298031185d00de1198bb680632b8c018807900960b5c073811901063fbc7fb824d040600dc9c980d906e210e4ba78ff10229020e02582d701ce0464126803704060b649c9837101b210e4ba7808308ba00cc054901d201a3dc481680cf8a8e0452054c6c91871020ea60804b05ae2b8c09c80568097033c5718031801608cc08c8bb6804f002c02d804b0c92508a00cc0790032009c9c38b11164a0494811402780f2014c00c8027010639c409d80312049020e35d902e804f00cc03c8053017e006404180a901e6002c067802705ae402a079c6c90c9230aa054c053006601e43648387026202a469080f3071e0e346388c9301a211f2098c649001603ce029812f019d020e7f980831ff1006603c804f00323fcc0798033097a30a2079c6010549006602980bf009e150460480c900f20064019860116390066029807909a62c4493580cf00160adc324845d089e3a4402d901501e62b7c57180190ff1033e08c824e817f02fc0678032824b041c4b040cf80f2049205fc04f054a180480d80dd28fd01962a08130809f013c029c0cf00ed013e03c8065205639c4013813b017e40b402789d115be014c7f68141010640843418d2482830194815813b01db25ec8164053a72659047a0805303f60114112406580ca302415285df185d019635d85dd0282019407694270232225a076c0770dfa03443e380ec8283177408c902d027a05040908117097e2744a138adf014231e20a0c43f20265d1c8108439008a111422586d100663a34ae882a30d522b8a09ec24d049e00dc777413b804e4b6207ac34906860c7c07a41399d7202aa09bd131015d01be2e58001087247e428985348007000c037405d8006017209ac0031315010e0018042801b000c00640b1800602c2004c6790011023604680088267000c925413180060ffa097c003197104b6001949c8257000c7f5412580065a92091c003131104860018c60823f000c55f411b8006316a08ccb8d0011045e0018cda822b000c21141138006540a088c0032cc9043e0018ab0821b000c62840ff8006403a07ec0032d6103ee001960881f3000cb2740f78006264a039c00300e503d6001946a81e3000c61f40ef80061572076c0032add03ae0018c6881c3000cba0401f8006007a06fc00329d10376001940481b7000caa940d9a72a002206bc003125d034e2d5800881a31c9c00440cf8e460022066c5a90011032e0018c468193000c5e940c780062f42062c003179d030e00183b88183000c0f140bf80060c5205ec00303c902ee00181dc8173000c0f040b780062f6205ac00317b902be0018ace815b000c5eb40ab80062f82054c0031965029e3398008813f000c5d1409780060c3a040c73b001101de39e800880eb000c59b406780062ee202cc003190d01362d18008807f000c8148ace807b000cb4c8b72806700cc00b403980065942019c0030012013474580390cfe0ca401e81bd006600049da85a302b6501465c87d9204e19dc45e8ff502de3b84791968b267e092c02c8fb480670024001803d037a0134745867f0d7a0584791816f204e16ac65c87d91fea00cc2239016806701347458f2302de409c01f8009021600cc0268e8b00720ca403386770cfa020412594c507a6002caec8fb5056e07ac086403d8006) (ReplayFast.packedGroup 5 0x2e2008c0690225003e000801d0e2e560ca8e8a1b0c360bc406b82eb00ea031c17982e505be003c2568191101e004400988690c96026c97d89ab189a216c1b283d700561092009c01d01325bf434d80c48023186c444888b10ba21ac04d92fa801f0004063822f0d960314444869b2df9001600282f1016e007438b80d705ca0d74007809f063e011400f861b1436560ca8e81b9074605e43fb80110461001661c82f10155000e571802115762b7c011804515b2014400b8adb004a0e1c01f8013002a000c0028028804b000456987af0ff20fbc1fa84d3026e26d45684023854a008455d8adf004608d4094804915a1008e00095ac80430e04057401f95b20bc4056401395c632a4057400795b2307cba180ac800b173c18f8517030e171404380208003014400c85cb002e000400985350a7a1c0c289913f003e001400380dd0871007e00c85cb002614d428985150dfe14f400b8079005a0114012810700e6007c011802f00aa1a74926808a803f00642e580130a7a041c03985350e06009400f813306e5007e012801f0bdd009601280cd00261f7a012c0cd0226009404880fe804b0334968401d8d6205e2009c01325a1000e0468002803302040014013880614bc02f802d0b96004c010401781a2002a009c1992b71003e00183290081003603f810d00fa03f2005c041000500260048a9315750026174800c800b000c04084608007000c06980510006013400280d1025e002407a80b904964e4c19083471c7e04aa004c0b90006016466394f4800b000c026899700a20014001804d054a0024064809f002e02bc05b80ab01421d8c00780668013001400582a500122b2c001857d0c0a213c82194f315c5002600180cd002600640048bfa8033000c0668ba68027000c026801d18122ea4004c0130012006200ec0050026002c1528003009a005c26b8851105a42940938059286d002e00282a500060134009800b15c600660558bb7185e02841bd800f1799002e2ef80c918122b545d4800984660e3c004800a8027117c0014009912e5324a608056800b034c001c003008a0884002845d023200240298039021a003c4fd4009800a000c004400d85da2b7a004c6e3012d0016029800300f20014022801300120032009c003007100262ee88a8800b00cc08c80450012000c03c80050072000c006c0f90006088407e8003012e00c450d800d1f4a08445a1400980f2000c04b80d9027a002421c90cd0072112c4fd4009899a132c08b804501b2013c0018031044208040e280eb2fc20e3c300900a800b000c11080d9009e025c30097e11f6601947d2400382320364001800501ca))) (q (q (ReplayFast.packedGroup 3 0x1e444587cd011e21ac62f8213041e0dec13e801900a21aec00997431436517c1c891470fb612cc406801b199a109408590030a7e153c08d81611efd004e00084148023003c00281790d464f6c9e196c2801f003c03c8051000a30e461784dd10ba222417396c2801f000460183f517e600ec052400580a2003c05780b7000a01d402280ad083202aa002c04502f202b400080ab000a02bc063800b00f202d402886a3016e1b3438b88892b0621744398f090f5a031434d8011008d0016022800500a202da002c0ad015e0014007c0790169001636386450156001438b801d00ce560c9b680b1001e05e2008c0110b9e) (ReplayFast.packedGroup 2 0x4406d810f02f2004c028957a802700045ff807d17de0fd49ed885b208600149e78faf2b56118c1308bb329ca061cb088042802300141c1800f00f20bc40bc86a307365b0c62f8889041a21cc2f5826100221a6c084813514e6584408940118022003c0bc86a30c3a0014b61888910e61a1c1ea85eb05e2)) (q (ReplayFast.packedGroup 1 0x741c6826f17850006007808500f2003c07c8005000201e400780090c620e040068b390022014407d4011a6064f0c3d6400180020444007c00f00f2) (ReplayFast.packedGroup 0 0x8079000500060008005008a309c005807900a2308c60f82f1000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42484 : (runProg 6 (evenMask 217) (s42484,get4 s42484 0) p42484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h76 h80 h84 h90 h100 h109 h116 h117 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s42484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,Z7727,(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1739 100),(R (R Z5380 u26 26) u90 90),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2459,Z6606,Z2459,Z2459⟩⟩,⟨⟨(R Z164 u36 36),Z3823,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u30 Z1078 30),(R (R Z4946 u26 26) u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1951,Z5516,Z1951,Z1951⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6832,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4149 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1212,(R (R Z5114 u84 84) u127 127),Z1212,Z1212⟩,⟨(R u100 Z2075 100),Z5840,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z2962 121),Z7082,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u109 Z629 109),Z4346,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5282,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2245,Z6202,Z2245,Z2245⟩,⟨Z3378,Z7307,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3677,(R Z7755 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4835 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1765,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1765,Z1765⟩,⟨(R u57 Z2521 57),Z6698,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z269,Z3861,Z269,Z269⟩,⟨Z1114,Z4984,Z1114,Z1114⟩,⟨Z1974,Z5615,Z1974,Z1974⟩,⟨Z2826,Z6887,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z430 65),Z4246,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z5163 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R Z5867 u127 127),Z2136,Z2136⟩,⟨(R u57 Z3034 57),(R Z7130 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z687,Z4445,Z687,Z687⟩,⟨Z1572,(R (R Z5313 u26 26) u90 90),Z1572,Z1572⟩,⟨Z2274,Z6374,Z2274,Z2274⟩,⟨Z3430,Z7503,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R Z4883 u76 76),Z943,Z943⟩,⟨(R u100 Z1848 100),Z5426,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2605,Z6751,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z309 7),(R Z3971 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R Z5066 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),(R Z5746 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6906,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4278 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1386,(R (R Z5202 u26 26) u90 90),Z1386,Z1386⟩,⟨Z2194,Z6010,Z2194,Z2194⟩,⟨(R u126 Z3205 126),Z7203,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4654,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1605 u127 127),(R (R Z5333 u26 26) u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6446,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3500,Z7561,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3780,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R (R Z4920 u84 84) u127 127),Z1023,Z1023⟩,⟨(R u100 Z1866 100),(R Z5480 u127 127),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2651,Z6801,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z329 71),(R Z4042 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1183,(R (R (R Z5086 u26 26) u84 84) u90 90),Z1183,Z1183⟩,⟨(R Z2053 u36 36),(R Z5784 u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2920,(R Z6996 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4302 u26 26) u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u30 Z1450 30),Z5230,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2225,Z6114,Z2225,Z2225⟩,⟨Z3328,(R Z7238 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z4749 u76 76),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u65 Z1695 65),(R (R (R Z5351 u26 26) u90 90) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2408,Z6522,Z2408,Z2408⟩,⟨Z3545,Z7623,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R Z7737 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,(R (R Z5385 u26 26) u90 90),Z1746,Z1746⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6626,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z194,Z3827,Z194,Z194⟩,⟨(R u30 Z1084 30),(R (R Z4950 u26 26) u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1956,Z5566,Z1956,Z1956⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6841 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4162 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1224,(R Z5141 u84 84),Z1224,Z1224⟩,⟨(R u57 Z2086 57),(R Z5846 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7096,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u109 Z641 109),Z4362,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1554,(R Z5297 u127 127),Z1554,Z1554⟩,⟨Z2252,Z6218,Z2252,Z2252⟩,⟨Z3385,Z7338,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,(R Z7760 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4862 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1789 u36 36),(R (R (R Z5408 u26 26) u90 90) u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2542 121),Z6718,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z289,Z3866,Z289,Z289⟩,⟨(R Z1123 u94 94),Z5024,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),Z5623,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2830,(R Z6891 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z444,(R (R Z4258 u26 26) u90 90),Z444,Z444⟩,⟨Z1341,(R (R Z5183 u84 84) u117 117),Z1341,Z1341⟩,⟨(R Z2160 u58 58),Z5958,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3058 121),(R Z7136 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z696,Z4514,Z696,Z696⟩,⟨Z1580,(R (R Z5318 u26 26) u90 90),Z1580,Z1580⟩,⟨(R u100 Z2282 100),Z6390,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3441,Z7515,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R (R Z4893 u76 76) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1853 100),Z5433,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2632,Z6760,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z3987 u26 26) u76 76) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R (R Z5072 u84 84) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z5758,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2888,Z6926,Z2888,Z2888⟩⟩,⟨⟨Z499,(R (R Z4286 u26 26) u90 90),Z499,Z499⟩,⟨Z1391,(R (R Z5206 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2200,Z6030,Z2200,Z2200⟩,⟨(R (R Z3232 u61 61) u64 64),Z7214,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4674,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u80 Z1638 80),(R (R Z5337 u26 26) u90 90),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6466,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3506,Z7581,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,Z4927,Z1049,Z1049⟩,⟨(R Z1897 u45 45),(R Z5493 u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2659,Z6807,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4060 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1193,(R Z5092 u84 84),Z1193,Z1193⟩,⟨Z2059,(R Z5788 u127 127),Z2059,Z2059⟩,⟨(R u57 Z2940 57),Z7040,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z548,(R (R Z4306 u26 26) u90 90),Z548,Z548⟩,⟨Z1484,Z5237,Z1484,Z1484⟩,⟨Z2232,Z6134,Z2232,Z2232⟩,⟨Z3339,(R Z7250 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z811,(R Z4769 u76 76),Z811,Z811⟩,⟨(R u65 Z1703 65),(R (R Z5367 u26 26) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2423 u45 45),(R Z6542 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3551,Z7638,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3661,(R Z7743 u28 28),(R u1 Z13 1)⟩,⟨Z877,(R (R (R Z4794 u26 26) u76 76) u90 90),Z877,Z877⟩,⟨(R u100 Z1752 100),(R (R (R Z5389 u26 26) u90 90) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u80 Z2493 80),Z6650,(R u80 Z2493 80),(R u80 Z2493 80)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3831,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1093 30),Z4957,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1963,(R Z5577 u117 117),Z1963,Z1963⟩,⟨(R u126 Z2809 126),(R Z6847 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4176 u84 84) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1231 u84 84),(R Z5148 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5852 u127 127),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z3020 57),Z7100,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z657,Z4386,Z657,Z657⟩,⟨Z1562,Z5305,Z1562,Z1562⟩,⟨Z2261,(R Z6254 u28 28),Z2261,Z2261⟩,⟨Z3412,Z7383,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,Z7808,(R u65 Z30 65)⟩,⟨Z924,(R Z4866 u76 76),Z924,Z924⟩,⟨(R u100 Z1794 100),(R (R (R Z5412 u26 26) u90 90) u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2560,Z6732,Z2560,Z2560⟩⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,⟨(R Z1128 u94 94),(R Z5046 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1990 7),(R Z5642 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,Z6895,Z2836,Z2836⟩⟩,⟨⟨Z462,(R (R Z4262 u26 26) u90 90),Z462,Z462⟩,⟨Z1369,(R (R Z5192 u84 84) u127 127),Z1369,Z1369⟩,⟨Z2175,Z5978,Z2175,Z2175⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7154,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4551 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1585,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1585,Z1585⟩,⟨(R u109 Z2325 109),(R Z6410 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3447,(R Z7522 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R Z4904 u84 84),Z969,Z969⟩,⟨(R u100 Z1857 100),Z5438,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 Z2642 116),Z6768,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4006 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2024,Z5769,Z2024,Z2024⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6961 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z515,(R (R Z4291 u26 26) u90 90),Z515,Z515⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5217,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2212,Z6058,Z2212,Z2212⟩,⟨Z3317,Z7219,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z788 80),(R Z4726 u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1659,(R (R Z5342 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u126 Z2386 126),Z6490,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3515,(R Z7589 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3801,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1060,Z4935,Z1060,Z1060⟩,⟨Z1924,Z5500,Z1924,Z1924⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6813,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4125 u26 26) u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1200,(R (R Z5101 u84 84) u127 127),Z1200,Z1200⟩,⟨(R u100 Z2067 100),Z5804,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2949 121),Z7044,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z4311 u26 26) u90 90) u127 127),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5267 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2236,Z6154,Z2236,Z2236⟩,⟨Z3353,(R Z7256 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z823 1),(R Z4774 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1718,(R (R Z5371 u26 26) u90 90),Z1718,Z1718⟩,⟨(R u109 Z2428 109),(R Z6558 u28 28),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3608,(R Z7690 u28 28),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3670,(R Z7750 u28 28),(R u1 Z17 1)⟩,⟨(R Z889 u26 26),(R (R (R (R Z4798 u26 26) u76 76) u90 90) u127 127),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1756,(R (R Z5400 u26 26) u90 90),Z1756,Z1756⟩,⟨Z2507,Z6674,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,Z4969,Z1106,Z1106⟩,⟨Z1969,(R (R Z5583 u117 117) u127 127),Z1969,Z1969⟩,⟨(R u126 Z2816 126),Z6878,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4190 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z5155 u84 84),Z1235,Z1235⟩,⟨(R u121 Z2123 121),(R Z5858 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3030 57),Z7114,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u80 Z679 80),Z4411,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1566,(R (R Z5309 u117 117) u127 127),Z1566,Z1566⟩,⟨Z2269,Z6358,Z2269,Z2269⟩,⟨Z3424,Z7492,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,Z7827,(R u65 Z34 65)⟩,⟨Z938,(R (R Z4872 u76 76) u117 117),Z938,Z938⟩,⟨Z1817,(R (R (R Z5416 u26 26) u90 90) u127 127),Z1817,Z1817⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6738 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z297,Z3885,Z297,Z297⟩,⟨(R u7 Z1137 7),(R Z5056 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R Z5652 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2851,Z6900,Z2851,Z2851⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4272 u26 26) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1375,(R (R Z5197 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2186,Z5994,Z2186,Z2186⟩,⟨(R u116 Z3106 116),Z7167,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z725 7),Z4598,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1601 u127 127),(R (R Z5327 u26 26) u90 90),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u109 Z2334 109),Z6426,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3489,(R Z7528 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R Z4911 u84 84),Z982,Z982⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5468,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2646 116),(R Z6796 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4026 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2044,(R Z5779 u117 117),Z2044,Z2044⟩,⟨(R u116 Z2911 116),Z6988,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z531,(R (R (R Z4298 u26 26) u90 90) u117 117),Z531,Z531⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5221 u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2221,Z6078,Z2221,Z2221⟩,⟨Z3322,Z7224,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u1 Z1675 1),(R (R Z5347 u26 26) u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2393 126),Z6506,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3522,(R Z7593 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z155,Z3808,Z155,Z155⟩,⟨(R Z1074 u117 117),(R (R Z4941 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1937,(R Z5507 u127 127),Z1937,Z1937⟩,⟨(R u116 Z2703 116),Z6818,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4130 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1205,(R Z5108 u84 84),Z1205,Z1205⟩,⟨Z2071,(R Z5812 u117 117),Z2071,Z2071⟩,⟨(R u121 Z2955 121),Z7052,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z620,Z4330,Z620,Z620⟩,⟨(R Z1499 u125 125),Z5275,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2240,Z6182,Z2240,Z2240⟩,⟨Z3372,Z7279,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z840 65),(R Z4779 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1732,(R (R Z5376 u26 26) u90 90),Z1732,Z1732⟩,⟨(R u109 Z2438 109),Z6578,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3613,(R Z7694 u28 28),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,Z7729,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1740 100),(R (R (R Z5381 u26 26) u90 90) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6610,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R Z165 u36 36),Z3824,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1079,(R (R Z4947 u26 26) u90 90),Z1079,Z1079⟩,⟨Z1952,Z5519,Z1952,Z1952⟩,⟨Z2735,Z6835,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z366 71),(R Z4150 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1217,(R Z5118 u84 84),Z1217,Z1217⟩,⟨Z2076,Z5841,Z2076,Z2076⟩,⟨(R u121 Z2963 121),Z7084,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z631,Z4350,Z631,Z631⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5283,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2246,Z6206,Z2246,Z2246⟩,⟨Z3380,Z7308,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3689,(R Z7756 u28 28),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R Z4836 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1779,(R (R Z5405 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u57 Z2522 57),Z6706,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z270,Z3862,Z270,Z270⟩,⟨Z1115,Z5007,Z1115,Z1115⟩,⟨Z1975,Z5618,Z1975,Z1975⟩,⟨Z2827,Z6888,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z431 65),Z4248,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R (R Z5164 u84 84) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,(R Z5868 u127 127),Z2151,Z2151⟩,⟨(R u121 Z3046 121),(R Z7132 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4455 u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1574,(R (R Z5314 u26 26) u90 90),Z1574,Z1574⟩,⟨(R u100 Z2276 100),Z6378,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3434,Z7508,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3750,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z954,(R Z4886 u76 76),Z954,Z954⟩,⟨(R u100 Z1849 100),Z5428,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2611,Z6753,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z3978 u76 76) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1146 7),(R Z5067 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),Z5754,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2876 u127 127),(R Z6907 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4279 u26 26) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1388,(R (R Z5203 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2196,Z6014,Z2196,Z2196⟩,⟨(R u126 Z3207 126),Z7204,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4659 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,(R (R Z5334 u26 26) u90 90),Z1606,Z1606⟩,⟨(R (R u109 Z2345 109) u125 125),Z6450,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3501,Z7563,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z87,Z3782,Z87,Z87⟩,⟨Z1032,(R (R Z4921 u26 26) u90 90),Z1032,Z1032⟩,⟨Z1871,Z5488,Z1871,Z1871⟩,⟨Z2655,Z6802,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4046 u76 76) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1187,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),Z1187,Z1187⟩,⟨(R Z2055 u36 36),(R (R Z5785 u117 117) u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u116 Z2923 116),(R Z6997 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4303 u26 26) u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u30 Z1455 30),(R Z5231 u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2226,Z6118,Z2226,Z2226⟩,⟨Z3333,Z7244,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z808 80),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u65 Z1698 65),(R (R Z5363 u26 26) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2409,Z6530,Z2409,Z2409⟩,⟨Z3546,Z7626,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R Z7738 u28 28),(R u1 Z9 1)⟩,⟨Z859,(R (R (R Z4790 u26 26) u76 76) u90 90),Z859,Z859⟩,⟨(R u100 Z1749 100),(R (R (R Z5386 u26 26) u90 90) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u80 Z2484 80),Z6634,(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3828,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1087 30),(R (R (R Z4951 u26 26) u90 90) u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1957,(R Z5573 u117 117),Z1957,Z1957⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6843 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z387,(R Z4166 u84 84),Z387,Z387⟩,⟨Z1228,(R Z5142 u84 84),Z1228,Z1228⟩,⟨(R u57 Z2091 57),(R Z5848 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4366 u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1556,(R Z5302 u127 127),Z1556,Z1556⟩,⟨Z2254,Z6222,Z2254,Z2254⟩,⟨Z3386,(R Z7357 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3707,(R Z7763 u28 28),(R u65 Z26 65)⟩,⟨Z917,(R Z4863 u76 76),Z917,Z917⟩,⟨(R Z1790 u36 36),(R (R Z5409 u26 26) u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2547 121),Z6719,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z290,Z3868,Z290,Z290⟩,⟨(R Z1124 u94 94),Z5036,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1984 7),(R Z5624 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2832,Z6892,Z2832,Z2832⟩⟩,⟨⟨Z453,(R (R Z4259 u26 26) u90 90),Z453,Z453⟩,⟨Z1358,(R Z5184 u84 84),Z1358,Z1358⟩,⟨(R (R Z2161 u46 46) u58 58),Z5962,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z7141,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z703 u94 94),Z4518,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1581,(R (R Z5320 u26 26) u90 90),Z1581,Z1581⟩,⟨(R u100 Z2285 100),Z6398,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3443,Z7517,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R (R Z4897 u76 76) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5434,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2634 u52 52),Z6761,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z5759,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6948,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z500,(R (R Z4287 u26 26) u90 90),Z500,Z500⟩,⟨Z1392,(R (R (R Z5207 u26 26) u90 90) u127 127),Z1392,Z1392⟩,⟨Z2204,Z6046,Z2204,Z2204⟩,⟨(R (R Z3233 u61 61) u64 64),Z7216,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4698,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u80 Z1640 80),(R (R Z5338 u26 26) u90 90),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6470,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3509,Z7583,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1050,Z4930,Z1050,Z1050⟩,⟨(R u109 Z1899 109),(R Z5495 u117 117),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2665,(R Z6808 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z334,Z4078,Z334,Z334⟩,⟨Z1195,(R Z5093 u84 84),Z1195,Z1195⟩,⟨(R u100 Z2061 100),Z5799,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2945 57),Z7041,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z550,(R (R Z4307 u26 26) u90 90),Z550,Z550⟩,⟨Z1485,Z5238,Z1485,Z1485⟩,⟨Z2233,Z6138,Z2233,Z2233⟩,⟨Z3341,(R Z7252 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),(R Z4770 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R (R Z5368 u26 26) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2425 u45 45),(R Z6546 u28 28),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3572,Z7639,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,(R Z7744 u28 28),(R u1 Z14 1)⟩,⟨Z880,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),Z880,Z880⟩,⟨(R u100 Z1753 100),(R (R Z5397 u26 26) u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u80 Z2495 80),Z6654,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3833,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1099 u54 54),Z4959,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1965,Z5578,Z1965,Z1965⟩,⟨(R u126 Z2812 126),Z6852,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4178 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1232,(R Z5150 u84 84),Z1232,Z1232⟩,⟨(R u121 Z2117 121),(R Z5853 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),Z7102,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u30 Z660 30),Z4394,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1563,(R Z5306 u127 127),Z1563,Z1563⟩,⟨(R Z2264 u36 36),Z6270,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3413,Z7489,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,Z7822,(R u65 Z31 65)⟩,⟨Z926,(R (R Z4867 u76 76) u127 127),Z926,Z926⟩,⟨(R u100 Z1796 100),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6734,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z294,Z3882,Z294,Z294⟩,⟨Z1129,(R Z5050 u127 127),Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5644,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2848,Z6896,Z2848,Z2848⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4263 u26 26) u90 90),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1370,(R (R Z5193 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2177,Z5982,Z2177,Z2177⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7155,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4554,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1590,(R (R Z5324 u26 26) u90 90),Z1590,Z1590⟩,⟨(R u109 Z2326 109),Z6414,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3449,(R Z7524 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,(R (R (R Z4905 u26 26) u84 84) u90 90),Z971,Z971⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5440,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2643 116),Z6793,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4010 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,Z5771,Z2030,Z2030⟩,⟨(R u116 Z2905 116),Z6978,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z517,(R (R Z4292 u26 26) u90 90),Z517,Z517⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5218 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2217,(R Z6062 u28 28),Z2217,Z2217⟩,⟨Z3318,Z7220,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z794 80),(R Z4727 u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u1 Z1663 1),(R (R Z5343 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2388 126),(R Z6494 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3517,(R Z7590 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3803,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R (R Z4937 u26 26) u90 90),Z1070,Z1070⟩,⟨Z1925,(R Z5502 u127 127),Z1925,Z1925⟩,⟨(R u116 Z2697 116),Z6814,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1201,(R Z5102 u84 84),Z1201,Z1201⟩,⟨(R u100 Z2068 100),Z5805,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2951 121),Z7047,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R Z4312 u26 26) u90 90) u127 127),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5268,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2237,Z6158,Z2237,Z2237⟩,⟨Z3355,Z7258,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z825 1),(R Z4775 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1720,(R (R (R Z5372 u26 26) u90 90) u127 127),Z1720,Z1720⟩,⟨(R u109 Z2429 109),(R Z6566 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3609,(R Z7691 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R Z7751 u28 28),(R u1 Z18 1)⟩,⟨Z897,(R Z4821 u76 76),Z897,Z897⟩,⟨Z1757,(R (R Z5401 u26 26) u90 90),Z1757,Z1757⟩,⟨(R u57 Z2509 57),Z6678,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨Z1108,Z4973,Z1108,Z1108⟩,⟨Z1971,(R Z5585 u127 127),Z1971,Z1971⟩,⟨(R u126 Z2818 126),Z6880,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4191 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R (R Z5156 u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z5860,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3031 57),(R Z7118 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4418 u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1568,Z5310,Z1568,Z1568⟩,⟨(R u100 Z2270 100),(R Z6362 u28 28),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3425,Z7494,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨Z940,(R Z4873 u76 76),Z940,Z940⟩,⟨(R u100 Z1845 100),(R (R (R Z5417 u26 26) u90 90) u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 Z2590 116),Z6739,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3903 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z5719,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6903,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4274 u26 26) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1376,(R (R Z5198 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2187,Z5998,Z2187,Z2187⟩,⟨(R u116 Z3117 116),Z7169,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4602,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1602 u127 127),(R (R Z5329 u26 26) u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u109 Z2336 109),Z6430,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3491,(R Z7530 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4914 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u100 Z1862 100),(R Z5472 u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 Z2647 116),Z6797,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4030 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2046,Z5780,Z2046,Z2046⟩,⟨Z2914,(R Z6992 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z535,(R (R (R Z4299 u26 26) u90 90) u117 117),Z535,Z535⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5224,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2222,Z6082,Z2222,Z2222⟩,⟨Z3323,Z7226,Z3323,Z3323⟩⟩,⟨⟨(R u80 Z804 80),(R Z4741 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1689 65),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2394 126),Z6510,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,(R Z7594 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z158,Z3809,Z158,Z158⟩,⟨(R Z1075 u117 117),(R (R Z4942 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5508 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6825,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4131 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1206,(R Z5110 u84 84),Z1206,Z1206⟩,⟨Z2072,(R (R Z5813 u117 117) u127 127),Z2072,Z2072⟩,⟨(R u121 Z2956 121),Z7055,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z621 u45 45),Z4334,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5276 u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2241,Z6190,Z2241,Z2241⟩,⟨Z3373,Z7283,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z843 65),(R Z4781 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1734 u36 36),(R (R Z5377 u26 26) u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u109 Z2440 109),Z6582,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3620,(R Z7696 u28 28),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R Z7733 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1741 100),(R (R Z5383 u26 26) u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6614,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R Z166 u36 36),Z3825,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u30 Z1081 30),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1953,Z5553,Z1953,Z1953⟩,⟨Z2738,(R Z6839 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4151 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1222,(R (R Z5123 u84 84) u117 117),Z1222,Z1222⟩,⟨Z2080,(R Z5842 u127 127),Z2080,Z2080⟩,⟨(R (R u121 Z2964 121) u125 125),Z7088,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4355 u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5292,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2248,Z6210,Z2248,Z2248⟩,⟨Z3382,Z7309,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3690,(R Z7758 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4859 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1787 u36 36),(R (R Z5406 u26 26) u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2535 121),Z6713,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z285,Z3863,Z285,Z285⟩,⟨Z1118,Z5014,Z1118,Z1118⟩,⟨Z1976,Z5620,Z1976,Z1976⟩,⟨Z2828,Z6889,Z2828,Z2828⟩⟩,⟨⟨Z436,(R (R Z4254 u26 26) u90 90),Z436,Z436⟩,⟨(R u121 Z1279 121),(R Z5176 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5870 u117 117) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),(R Z7133 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 Z691 80),Z4459,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1578,(R (R Z5316 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u100 Z2279 100),Z6382,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3437,(R Z7512 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3752,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,(R Z4887 u76 76),Z958,Z958⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5429,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2613,(R Z6754 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z3985 u26 26) u76 76) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R (R Z5069 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z5755,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6913,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z493,(R (R Z4280 u26 26) u90 90),Z493,Z493⟩,⟨Z1389,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1389,Z1389⟩,⟨Z2197,Z6018,Z2197,Z2197⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7205 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4663,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u30 Z1608 30),(R (R Z5335 u26 26) u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6454 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3503,(R Z7568 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3783,Z88,Z88⟩,⟨Z1044,Z4922,Z1044,Z1044⟩,⟨(R Z1893 u45 45),Z5489,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2656,Z6803,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4058 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1189,(R Z5088 u84 84),Z1189,Z1189⟩,⟨(R u100 Z2057 100),Z5786,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z2928 u128 128),Z7017,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4304 u26 26) u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1458,Z5233,Z1458,Z1458⟩,⟨Z2228,Z6126,Z2228,Z2228⟩,⟨Z3335,(R Z7248 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z4754 u76 76) u84 84),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u65 Z1700 65),(R (R Z5364 u26 26) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2411,(R Z6534 u28 28),Z2411,Z2411⟩,⟨Z3547,Z7627,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3649,(R Z7740 u28 28),(R u1 Z10 1)⟩,⟨Z864,(R (R (R Z4792 u26 26) u76 76) u90 90),Z864,Z864⟩,⟨(R u100 Z1750 100),(R (R Z5387 u26 26) u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u80 Z2487 80),Z6638,(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3829,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z4952,Z1088,Z1088⟩,⟨Z1959,Z5574,Z1959,Z1959⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6844 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4170 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),(R (R Z5144 u84 84) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2093 57),Z5850,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3018,Z7098,Z3018,Z3018⟩⟩,⟨⟨Z646,Z4379,Z646,Z646⟩,⟨Z1557,(R Z5303 u117 117),Z1557,Z1557⟩,⟨Z2255,Z6230,Z2255,Z2255⟩,⟨Z3388,(R Z7358 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,(R Z7765 u28 28),(R u65 Z28 65)⟩,⟨Z921,(R (R Z4864 u76 76) u117 117),Z921,Z921⟩,⟨Z1791,(R (R Z5410 u26 26) u90 90),Z1791,Z1791⟩,⟨(R u121 Z2548 121),Z6720,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z291,Z3875,Z291,Z291⟩,⟨(R Z1126 u94 94),(R Z5043 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1986 7),(R Z5639 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2833,Z6893,Z2833,Z2833⟩⟩,⟨⟨Z455,(R (R Z4260 u26 26) u90 90),Z455,Z455⟩,⟨(R Z1363 u28 28),(R (R Z5187 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5966,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z7146,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z705,(R Z4539 u117 117),Z705,Z705⟩,⟨Z1582,(R (R Z5321 u26 26) u90 90),Z1582,Z1582⟩,⟨(R Z2291 u76 76),Z6402,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3445,Z7518,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3757,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),(R Z4901 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1855 100),Z5436,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2635 u52 52),Z6765,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3990 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),(R Z5760 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6949 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z503,(R (R Z4288 u26 26) u90 90),Z503,Z503⟩,⟨Z1393,Z5208,Z1393,Z1393⟩,⟨Z2206,Z6050,Z2206,Z2206⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7217 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4706 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u80 Z1649 80),(R (R (R Z5339 u26 26) u90 90) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6478,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3510,Z7584,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,Z4931,Z1051,Z1051⟩,⟨(R u109 Z1902 109),Z5496,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u116 Z2693 116),Z6809,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4086,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1197,(R Z5095 u84 84),Z1197,Z1197⟩,⟨(R u100 Z2062 100),Z5800,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z2946 57),Z7042,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z555,(R (R Z4308 u26 26) u90 90),Z555,Z555⟩,⟨Z1487,Z5240,Z1487,Z1487⟩,⟨Z2234,Z6142,Z2234,Z2234⟩,⟨Z3351,(R Z7253 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z817 1),(R Z4771 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1706,Z1706⟩,⟨Z2426,(R Z6550 u28 28),Z2426,Z2426⟩,⟨Z3575,(R Z7648 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R Z7747 u28 28),(R u1 Z15 1)⟩,⟨(R Z885 u26 26),(R (R (R Z4796 u26 26) u76 76) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u100 Z1754 100),(R (R Z5398 u26 26) u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u80 Z2498 80),Z6658,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3835,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z4960,Z1103,Z1103⟩,⟨Z1966,(R Z5580 u127 127),Z1966,Z1966⟩,⟨(R u126 Z2813 126),Z6865,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4186 u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1233 u84 84),(R Z5152 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2119 121),Z5854,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),Z7103,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u30 Z669 30),Z4397,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1564,(R Z5307 u117 117),Z1564,Z1564⟩,⟨(R Z2266 u36 36),Z6350,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3415,Z7490,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,Z7823,(R u65 Z32 65)⟩,⟨Z932,(R Z4869 u76 76),Z932,Z932⟩,⟨(R u100 Z1799 100),(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6735,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z295,Z3883,Z295,Z295⟩,⟨(R u7 Z1132 7),(R Z5052 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z5646 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2849,Z6897,Z2849,Z2849⟩⟩,⟨⟨Z473,(R (R Z4269 u26 26) u90 90),Z473,Z473⟩,⟨Z1372,(R (R Z5194 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2183,Z5986,Z2183,Z2183⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7158,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4570,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1591,(R (R Z5325 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u109 Z2330 109),Z6418,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3452,(R Z7526 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,(R Z4907 u84 84),Z973,Z973⟩,⟨(R u100 Z1859 100),Z5441,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2644 116),Z6794,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4014 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2033,Z5772,Z2033,Z2033⟩,⟨Z2908,(R Z6982 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z518,(R (R Z4294 u26 26) u90 90),Z518,Z518⟩,⟨(R (R Z1443 u76 76) u90 90),Z5219,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2219,Z6070,Z2219,Z2219⟩,⟨Z3319,Z7222,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z798 80),(R Z4730 u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u1 Z1666 1),(R (R Z5345 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2390 126),Z6498,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,(R Z7591 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3805,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z4938 u26 26) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1928,(R (R Z5505 u117 117) u127 127),Z1928,Z1928⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6815,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1202,(R Z5104 u84 84),Z1202,Z1202⟩,⟨(R u100 Z2069 100),(R Z5806 u127 127),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2952 121),Z7049,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4318,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5270,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2238,Z6166,Z2238,Z2238⟩,⟨Z3357,Z7261,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z827 1),(R Z4777 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1729,(R (R Z5373 u26 26) u90 90),Z1729,Z1729⟩,⟨(R u109 Z2431 109),Z6570,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3610,(R Z7692 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R Z7753 u28 28),(R u65 Z19 65)⟩,⟨Z909,(R Z4828 u76 76),Z909,Z909⟩,⟨Z1758,(R (R (R Z5402 u26 26) u90 90) u127 127),Z1758,Z1758⟩,⟨(R u57 Z2512 57),Z6686,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z267,Z3859,Z267,Z267⟩,⟨Z1109,Z4974,Z1109,Z1109⟩,⟨Z1972,(R Z5586 u127 127),Z1972,Z1972⟩,⟨(R Z2821 u117 117),Z6884,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4192 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1254 57),(R Z5158 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5861 u127 127),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3032 57),Z7124,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 Z682 80),Z4427,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1569,(R Z5311 u127 127),Z1569,Z1569⟩,⟨Z2271,Z6366,Z2271,Z2271⟩,⟨Z3427,Z7496,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,(R Z4874 u76 76),Z941,Z941⟩,⟨(R u100 Z1846 100),Z5422,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 Z2599 116),Z6744,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3911 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R Z5059 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z5720,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6904,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4275 u26 26) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1379,(R (R Z5199 u26 26) u90 90),Z1379,Z1379⟩,⟨Z2188,Z6002,Z2188,Z2188⟩,⟨(R Z3120 u128 128),Z7184,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4614,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1603 u127 127),(R (R Z5330 u26 26) u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u109 Z2339 109),Z6434,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3495,Z7535,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3776,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4917 u84 84) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5474,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2648 116),Z6799,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4034 u76 76) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1177,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z1177,Z1177⟩,⟨Z2050,(R Z5782 u127 127),Z2050,Z2050⟩,⟨(R u116 Z2916 116),(R Z6993 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z538,(R (R (R Z4300 u26 26) u90 90) u117 117),Z538,Z538⟩,⟨Z1447,Z5225,Z1447,Z1447⟩,⟨Z2223,Z6098,Z2223,Z2223⟩,⟨Z3325,Z7227,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4744 u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u65 Z1692 65),(R (R Z5349 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z6514,Z2401,Z2401⟩,⟨Z3525,(R Z7596 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z162,Z3818,Z162,Z162⟩,⟨Z1076,(R (R Z4943 u26 26) u90 90),Z1076,Z1076⟩,⟨(R (R Z1948 u46 46) u54 54),Z5512,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z6829 u28 28),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4137 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1207,(R (R Z5111 u84 84) u117 117),Z1207,Z1207⟩,⟨(R u100 Z2073 100),Z5814,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2957 121),Z7057,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z625 u45 45),Z4342,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5278,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2242,(R Z6194 u28 28),Z2242,Z2242⟩,⟨Z3375,Z7287,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z845 65),(R Z4782 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1735 u36 36),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2452 u127 127),Z6586,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3632,Z7715,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R Z7734 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4788 u26 26) u76 76) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,(R (R Z5384 u26 26) u90 90),Z1744,Z1744⟩,⟨(R (R Z2479 u16 16) u64 64),Z6618,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3826,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1082,(R (R Z4949 u26 26) u90 90),Z1082,Z1082⟩,⟨Z1954,(R Z5558 u127 127),Z1954,Z1954⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6840 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4154 u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1223,(R (R Z5126 u84 84) u127 127),Z1223,Z1223⟩,⟨Z2083,Z5844,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7091,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u109 Z635 109),Z4358,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨Z2249,Z6214,Z2249,Z2249⟩,⟨Z3384,(R Z7322 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3691,(R Z7759 u28 28),(R u65 Z24 65)⟩,⟨(R Z915 u90 90),(R Z4861 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1788 u36 36),(R (R (R Z5407 u26 26) u90 90) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2541 121),Z6717,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z288,Z3864,Z288,Z288⟩,⟨Z1121,Z5023,Z1121,Z1121⟩,⟨Z1977,Z5622,Z1977,Z1977⟩,⟨Z2829,Z6890,Z2829,Z2829⟩⟩,⟨⟨Z440,(R (R Z4256 u26 26) u90 90),Z440,Z440⟩,⟨(R u121 Z1280 121),(R (R Z5182 u84 84) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5954,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),(R Z7134 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4467 u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1579,(R (R Z5317 u26 26) u90 90),Z1579,Z1579⟩,⟨Z2280,Z6386,Z2280,Z2280⟩,⟨Z3439,Z7513,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3753,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z961,(R (R Z4888 u76 76) u127 127),Z961,Z961⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5432,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2629,Z6755,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R Z5071 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),(R Z5757 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,Z6918,Z2878,Z2878⟩⟩,⟨⟨Z497,(R (R Z4285 u26 26) u90 90),Z497,Z497⟩,⟨Z1390,(R (R Z5205 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2198,Z6026,Z2198,Z2198⟩,⟨Z3231,Z7211,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z746 71),(R Z4671 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1637,Z1637⟩,⟨(R (R u109 Z2347 109) u125 125),Z6462,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3505,(R Z7578 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z4926,Z1046,Z1046⟩,⟨Z1894,Z5492,Z1894,Z1894⟩,⟨Z2658,Z6805,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4059 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1191,(R Z5089 u84 84),Z1191,Z1191⟩,⟨Z2058,(R Z5787 u127 127),Z2058,Z2058⟩,⟨(R u57 Z2939 57),Z7039,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z545,(R (R Z4305 u26 26) u90 90),Z545,Z545⟩,⟨Z1461,(R Z5234 u127 127),Z1461,Z1461⟩,⟨Z2230,(R Z6130 u28 28),Z2230,Z2230⟩,⟨Z3337,(R Z7249 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u65 Z1701 65),(R (R Z5366 u26 26) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2422 u45 45),(R Z6538 u28 28),(R Z2422 u45 45),(R Z2422 u45 45)⟩,⟨Z3550,Z7629,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R Z7742 u28 28),(R u1 Z12 1)⟩,⟨Z868,(R (R (R Z4793 u26 26) u76 76) u90 90),Z868,Z868⟩,⟨(R u100 Z1751 100),(R (R Z5388 u26 26) u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u80 Z2489 80),Z6642,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1090 30),Z4956,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1960,(R Z5576 u127 127),Z1960,Z1960⟩,⟨(R Z2745 u61 61),(R Z6845 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4172 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1230 u84 84),(R (R Z5147 u84 84) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2112 121),(R Z5851 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3019 57),Z7099,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z652,Z4380,Z652,Z652⟩,⟨Z1560,Z5304,Z1560,Z1560⟩,⟨Z2258,Z6238,Z2258,Z2258⟩,⟨Z3390,Z7365,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R Z7767 u28 28),(R u65 Z29 65)⟩,⟨Z922,(R Z4865 u76 76),Z922,Z922⟩,⟨(R u100 Z1793 100),(R (R (R Z5411 u26 26) u90 90) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2556 u117 117),Z6726,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z292,Z3880,Z292,Z292⟩,⟨(R Z1127 u94 94),Z5044,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1987 7),Z5640,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2834,Z6894,Z2834,Z2834⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4261 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1364 u28 28),(R (R Z5191 u84 84) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2171,Z5974,Z2171,Z2171⟩,⟨Z3071,Z7147,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),Z4546,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1584,(R (R Z5322 u26 26) u90 90),Z1584,Z1584⟩,⟨(R u109 Z2323 109),Z6406,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3446,Z7521,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),(R (R Z4903 u76 76) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5437,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2640 116),Z6766,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3994 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z5768,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6955,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4290 u26 26) u90 90),Z514,Z514⟩,⟨Z1427,Z5212,Z1427,Z1427⟩,⟨Z2207,Z6054,Z2207,Z2207⟩,⟨(R (R Z3235 u61 61) u64 64),Z7218,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z787 80),(R Z4711 u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5341 u26 26) u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6482,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3512,(R Z7588 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3792,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,Z4932,Z1054,Z1054⟩,⟨(R Z1920 u117 117),(R Z5498 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2694 116),Z6811,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4097,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1199,(R Z5100 u84 84),Z1199,Z1199⟩,⟨Z2064,(R Z5803 u117 117),Z2064,Z2064⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7043 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z561,(R (R (R Z4310 u26 26) u90 90) u127 127),Z561,Z561⟩,⟨Z1490,Z5242,Z1490,Z1490⟩,⟨Z2235,Z6150,Z2235,Z2235⟩,⟨Z3352,(R Z7254 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z819 1),(R Z4773 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1712,(R (R Z5370 u26 26) u90 90),Z1712,Z1712⟩,⟨(R Z2427 u45 45),(R Z6554 u28 28),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3579,(R Z7688 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3666,(R Z7749 u28 28),(R u1 Z16 1)⟩,⟨Z887,(R (R (R Z4797 u26 26) u76 76) u90 90),Z887,Z887⟩,⟨Z1755,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1755,Z1755⟩,⟨(R Z2501 u128 128),Z6670,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3840,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,Z4961,Z1105,Z1105⟩,⟨Z1968,(R Z5581 u117 117),Z1968,Z1968⟩,⟨(R u126 Z2815 126),Z6866,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4189 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1234 u84 84),(R (R Z5153 u84 84) u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5857 u117 117),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z3029 57),Z7106,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4402,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1565,(R Z5308 u117 117),Z1565,Z1565⟩,⟨(R Z2267 u36 36),Z6354,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3422,(R Z7491 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,Z7824,(R u65 Z33 65)⟩,⟨Z935,(R Z4870 u76 76),Z935,Z935⟩,⟨Z1805,(R (R Z5415 u26 26) u90 90),Z1805,Z1805⟩,⟨(R (R Z2585 u54 54) u58 58),Z6737,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z296,Z3884,Z296,Z296⟩,⟨(R u7 Z1135 7),Z5054,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z5650,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2850,Z6898,Z2850,Z2850⟩⟩,⟨⟨Z484,(R (R Z4271 u26 26) u90 90),Z484,Z484⟩,⟨Z1373,(R (R Z5195 u26 26) u90 90),Z1373,Z1373⟩,⟨Z2185,(R Z5990 u28 28),Z2185,Z2185⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7159,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4586 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1600,(R (R (R Z5326 u26 26) u90 90) u127 127),Z1600,Z1600⟩,⟨(R u109 Z2332 109),Z6422,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3454,(R Z7527 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,(R Z4910 u84 84),Z976,Z976⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5463 u127 127),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2645 116),Z6795,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4022 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2038,(R Z5773 u127 127),Z2038,Z2038⟩,⟨(R u116 Z2910 116),Z6987,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z519,(R (R Z4295 u26 26) u90 90),Z519,Z519⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5220,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2220,Z6074,Z2220,Z2220⟩,⟨Z3321,Z7223,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z799 80),(R Z4734 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u1 Z1672 1),(R (R Z5346 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2391 126),Z6502,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,(R Z7592 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3806,Z141,Z141⟩,⟨(R Z1073 u117 117),(R (R Z4939 u26 26) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1931,Z5506,Z1931,Z1931⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6817,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1203,(R Z5105 u84 84),Z1203,Z1203⟩,⟨Z2070,(R Z5810 u127 127),Z2070,Z2070⟩,⟨(R u121 Z2953 121),Z7050,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z599,Z4327,Z599,Z599⟩,⟨(R (R Z1498 u94 94) u125 125),Z5274,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2239,Z6178,Z2239,Z2239⟩,⟨Z3359,Z7264,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z828 1),(R Z4778 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1731,(R (R Z5375 u26 26) u90 90),Z1731,Z1731⟩,⟨Z2432,Z6574,Z2432,Z2432⟩,⟨Z3611,(R Z7693 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R Z7754 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4829 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1763,(R (R Z5403 u26 26) u90 90),Z1763,Z1763⟩,⟨(R u57 Z2518 57),Z6690,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z268,Z3860,Z268,Z268⟩,⟨Z1112,Z4977,Z1112,Z1112⟩,⟨Z1973,Z5608,Z1973,Z1973⟩,⟨Z2825,Z6885,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),Z4242,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),(R Z5162 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5862 u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3033 57),(R Z7128 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z683,Z4443,Z683,Z683⟩,⟨Z1571,(R Z5312 u127 127),Z1571,Z1571⟩,⟨(R u100 Z2273 100),Z6370,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3428,Z7497,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3725,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z942,(R (R Z4875 u76 76) u127 127),Z942,Z942⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5425,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2602 116),Z6750,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3915,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R Z5064 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),(R Z5742 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2874 u117 117),Z6905,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4276 u26 26) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1384,(R (R Z5201 u26 26) u90 90),Z1384,Z1384⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨(R u126 Z3204 126),Z7202,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4618 u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1604 u127 127),(R (R Z5331 u26 26) u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6438,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3498,Z7548,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3778,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4919 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5475,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2649 116),Z6800,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4038 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R (R (R Z5085 u26 26) u84 84) u90 90),Z1182,Z1182⟩,⟨(R Z2052 u36 36),(R Z5783 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u116 Z2917 116),(R Z6995 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4301 u26 26) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u30 Z1449 30),Z5229,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2224,Z6102,Z2224,Z2224⟩,⟨Z3326,Z7234,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4746 u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u65 Z1694 65),(R (R Z5350 u26 26) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2407,Z6518,Z2407,Z2407⟩,⟨Z3534,Z7615,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3821,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1077,(R (R Z4945 u26 26) u90 90),Z1077,Z1077⟩,⟨(R (R Z1949 u46 46) u54 54),Z5515,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6830,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4145 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1210,(R Z5112 u84 84),Z1210,Z1210⟩,⟨(R u100 Z2074 100),(R Z5839 u117 117),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2961 121),Z7064,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z628,Z4343,Z628,Z628⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5279,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2243,Z6198,Z2243,Z2243⟩,⟨Z3376,Z7289,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4783 u76 76) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1736 u36 36),(R (R Z5379 u26 26) u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2454,Z6602,Z2454,Z2454⟩,⟨Z3633,Z7717,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42484 ok42484)
