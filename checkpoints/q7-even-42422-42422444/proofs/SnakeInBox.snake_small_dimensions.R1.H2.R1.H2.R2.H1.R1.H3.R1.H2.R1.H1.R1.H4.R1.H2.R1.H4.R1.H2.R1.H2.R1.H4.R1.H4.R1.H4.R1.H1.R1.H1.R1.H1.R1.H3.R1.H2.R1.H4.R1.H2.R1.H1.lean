import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s32870 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (node (lf 56628003282983) (lf 126450682724376) (lf 56628003282983) (lf 56628003282983)) (node (lf 1495239061920104460) (lf 7896071256936496496698) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1108016365720846534) (lf 8191029983444245594120) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 614411) (lf 102263641554984) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 954857684640038952) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 8486466149786613104704) (lf 14430150867) (lf 14430150867)) (node (lf 132507124990128) (lf 87970862596116) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10403111059) (lf 139646432870411) (lf 10403111059) (lf 10403111059)) (node (lf 102816283967642) (lf 1026915279751774252) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526963769369) (lf 9371927891819419615318) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204243271870) (lf 7674584212968361459744) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214846491) (lf 981902375571374166) (lf 2214846491) (lf 2214846491)) (node (lf 13758931139) (lf 981886979388424244) (lf 13758931139) (lf 13758931139)) (node (lf 140202699579599) (lf 1103500666028621846) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277119) (lf 7674638261661448142890) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 954868679756480536) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 8043735281518988918842) (lf 5436465223) (lf 5436465223)) (node (lf 130857723052202) (lf 828759097586614280) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 112711552835717) (lf 954857684640038923) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607917) (lf 125351036878888) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531270608053633044) (lf 8855464081656258527296) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023635) (lf 8191291198819703324692) (lf 2023635) (lf 2023635))) (node (node (lf 47830836387863) (lf 1008908577555300363) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691405471) (lf 7822284272944942678060) (lf 106115691405471) (lf 106115691405471)) (node (lf 1558295504352788506) (lf 9371954915616207143002) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 114359947362336) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 1117012562409111563) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 1144019866924613684) (lf 1630279) (lf 1630279)) (node (lf 123710025212113) (lf 1103489671851704356) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162443) (lf 13289062470) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 9060024344) (lf 9463472261) (lf 9463472261)) (node (lf 3288703013) (lf 1035944469373550616) (lf 3288703013) (lf 3288703013)) (node (lf 16040714439) (lf 9150566947541339553850) (lf 16040714439) (lf 16040714439)) (node (lf 69826572574799) (lf 82472767504396) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1695903) (lf 105557411659783) (lf 1695903) (lf 1695903)) (node (lf 3557187605) (lf 981890277923356712) (lf 3557187605) (lf 3557187605)) (node (lf 52232641372183) (lf 9150548943038434689100) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114800375) (lf 96767089967126) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143619751945) (lf 954868679756480519) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362592289) (lf 7896161321232462676012) (lf 4362592289) (lf 4362592289)) (node (lf 14832853205) (lf 9372063005305799114848) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 96768029491236) (lf 3277079) (lf 3277079))) (node (node (lf 15101075617) (lf 1144040757645852683) (lf 15101075617) (lf 15101075617)) (node (lf 13356277897) (lf 1117009263874179124) (lf 13356277897) (lf 13356277897)) (node (lf 15369789635) (lf 134703463465030) (lf 15369789635) (lf 15369789635)) (node (lf 3359063) (lf 122059079008326) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122439) (lf 123154362794008) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 1035951066443415576) (lf 3288719403) (lf 3288719403)) (node (lf 15101206733) (lf 8043699256020504772672) (lf 15101206733) (lf 15101206733)) (node (lf 17114718439) (lf 96766418878476) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 123151745187851) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287270054) (lf 1080981565829988392) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076798002144061571270) (lf 8412724220483030745172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905708437720) (lf 7674566195271317061658) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 8043618172539877081226) (lf 1080969472745799744) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 8855419034664868462636) (lf 13356277955) (lf 13356277955)) (node (lf 69825364418639) (lf 1103500665089097736) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457321) (lf 8781587017975575740452) (lf 3457321) (lf 3457321))) (node (node (lf 15235113123) (lf 954857684640038936) (lf 15235113123) (lf 15235113123)) (node (lf 12175202411205714526218) (lf 1035951066443415604) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1099008066820260004) (lf 5903588682303826657288) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3473761)))) (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 864793387331960856) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082829) (lf 8486367067296275890234) (lf 114912724082829) (lf 114912724082829)) (node (lf 1108016365720617126) (lf 6493974564656153624584) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1663115) (lf 125351036780551) (lf 1663115) (lf 1663115)) (node (lf 62125695688745) (lf 1026915279751708712) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698602707) (lf 8265123235300205346880) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 7453223277486374420500) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 918836583665713163) (lf 14161240211) (lf 14161240211)) (node (lf 483373) (lf 1144008871808237612) (lf 483373) (lf 483373)) (node (lf 15101272279) (lf 9371954913417183887446) (lf 15101272279) (lf 15101272279)) (node (lf 3162371) (lf 6494001599448057430048) (lf 3162371) (lf 3162371))) (node (node (lf 2080595991) (lf 1035945571099918422) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 1080966172666970164) (lf 125907840311491) (lf 125907840311491)) (node (lf 9371954918371161194654) (lf 1103486372645683226) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3506497) (lf 972878686393663536) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 1026926274868150296) (lf 11745468587) (lf 11745468587)) (node (lf 6375989323) (lf 8855392020763685584954) (lf 6375989323) (lf 6375989323)) (node (lf 1941733) (lf 12349145096) (lf 1941733) (lf 1941733))) (node (node (lf 1187979) (lf 1008900883591462956) (lf 1187979) (lf 1187979)) (node (lf 1080969475564880044) (lf 139646432870440) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510599237829) (lf 9150620994035402981440) (lf 121510599237829) (lf 121510599237829)) (node (lf 1728691) (lf 84672461881366) (lf 1728691) (lf 1728691))) (node (node (lf 10256777031044749778950) (lf 1026922976333217803) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 17114341567) (lf 8412580083304722071596) (lf 17114341567) (lf 17114341567)) (node (lf 122610379350171) (lf 9371981937213971415130) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260685) (lf 828753601907441700) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 1035951068658057312) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 1008918473160097844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123709890961569) (lf 1103478676869480486) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391821) (lf 14497022040) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 3489857547) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 981902372551442456) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 8855446063959214129210) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143398363182) (lf 6272613637970259607564) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1140957193) (lf 112159246352436) (lf 1140957193) (lf 1140957193)) (node (lf 12819308723) (lf 1144019866924613672) (lf 12819308723) (lf 12819308723)) (node (lf 122610110882003) (lf 9371972922318135263308) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783975) (lf 104463671476246) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573015638421454868) (lf 963875882433953856) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691389105) (lf 8486457131592242069548) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305037) (lf 9150666049822886068324) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 7674701308757696561188) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 94560953106456) (lf 2885984291) (lf 2885984291)) (node (lf 14564335813) (lf 1026938369496236084) (lf 14564335813) (lf 14564335813)) (node (lf 15504007331) (lf 16443228222) (lf 15504007331) (lf 15504007331)) (node (lf 3490135) (lf 118760812511306) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 126452897726488) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 1035953265466703896) (lf 3154468903) (lf 3154468903)) (node (lf 132505178579089) (lf 9371864829330008408128) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718383) (lf 5903633724897170210836) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940553) (lf 125353654517812) (lf 14026940553) (lf 14026940553)) (node (lf 1107989973884518550) (lf 1026943867054456872) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076798002144061472918) (lf 9371954912317672259668) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007277) (lf 972878684917268506) (lf 2007277) (lf 2007277))) (node (node (lf 10403094669) (lf 1144019867529101376) (lf 10403094669) (lf 10403094669)) (node (lf 13624729795) (lf 9150593961442522431532) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862875) (lf 1103475376589717516) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391789) (lf 828759099599880230) (lf 3391789) (lf 3391789))) (node (node (lf 55528894308389) (lf 1035922479140667416) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758980291) (lf 1035953265466703924) (lf 13758980291) (lf 13758980291)) (node (lf 1892455) (lf 6493920521460625080328) (lf 1892455) (lf 1892455)) (lf 3391845)))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 981886979388424216) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 7822338323837052616762) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906660523) (lf 8191075019440519381000) (lf 15906660523) (lf 15906660523))) (node (node (lf 81000834017446539126980612) (lf 94567060111404) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446953) (lf 1144008871808172072) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698569875) (lf 9150566950839874437184) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 96766955749396) (lf 811059) (lf 811059))) (node (node (lf 46732801155093) (lf 963872583899070522) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 7896044227642150830124) (lf 1564735) (lf 1564735)) (node (lf 136904298930389) (lf 9371981935014948159574) (lf 136904298930389) (lf 136904298930389)) (node (lf 3318163) (lf 96767761055776) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 1144031962157006934) (lf 6375596055) (lf 6375596055)) (node (lf 13758931077) (lf 954868679756480564) (lf 13758931077) (lf 13758931077)) (node (lf 1843297) (lf 1103478676466827296) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 108863462883376) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 12550791339) (lf 1144019866924613656) (lf 12550791339) (lf 12550791339)) (node (lf 14027448523) (lf 8265105217603160948794) (lf 14027448523) (lf 14027448523)) (node (lf 16175177933) (lf 8191291192222633558024) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695889) (lf 1026915279751708683) (lf 1695889) (lf 1695889)) (node (lf 1080969475564863632) (lf 981886979388424232) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9002984002601856041108) (lf 9372062987713613070400) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007253) (lf 8191075027137100775446) (lf 2007253) (lf 2007253))) (node (node (lf 14429708439) (lf 1080966172666970123) (lf 14429708439) (lf 14429708439)) (node (lf 12819325087) (lf 9371810775139363586092) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066907) (lf 8855464099248444571744) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 8191102056431446442020) (lf 3244303) (lf 3244303))) (node (node (lf 10625612834976808763408) (lf 1117015861950873696) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15503777987) (lf 1117004865827602484) (lf 15503777987) (lf 15503777987)) (node (lf 1013431976714698912) (lf 16443064362) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178833) (lf 108864402407486) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221666949) (lf 102263909990424) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 1117010363385823256) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644407632502292496) (lf 8855464078357723643962) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175194343) (lf 90169349013516) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731785) (lf 116557292929076) (lf 2214731785) (lf 2214731785)) (node (lf 12819308695) (lf 963886874261880872) (lf 12819308695) (lf 12819308695)) (node (lf 122610110881943) (lf 9150666036628746534988) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023655) (lf 7969930271034297679894) (lf 2023655) (lf 2023655))) (node (node (lf 10404368998033136959498) (lf 981890277923356683) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115624272048) (lf 8043744281021662281772) (lf 106115624272048) (lf 106115624272048)) (node (lf 1810637) (lf 9372063014101892137072) (lf 1810637) (lf 1810637)) (node (lf 3211553) (lf 7453376408669798318116) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 116553870016536) (lf 11208532131) (lf 11208532131)) (node (lf 118761216065732) (lf 1144031961552699444) (lf 118761216065732) (lf 118761216065732)) (node (lf 195719848542276) (lf 16443326538) (lf 195719848542276) (lf 195719848542276)) (node (lf 3473755) (lf 122060286967896) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9739988966106397196292) (lf 136347495104523) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449600047) (lf 1144040757645852696) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 8412670166292385923136) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 7969669061156398088212) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 131948911951883) (lf 1204243) (lf 1204243)) (node (lf 4228341787) (lf 1144039658134208552) (lf 4228341787) (lf 4228341787)) (node (lf 66526426882133) (lf 9371972926716181774420) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089087) (lf 7969930273233320935450) (lf 2089087) (lf 2089087))) (node (node (lf 14832378005) (lf 1035940071326973963) (lf 14832378005) (lf 14832378005)) (node (lf 15235375299) (lf 9150611975841031946284) (lf 15235375299) (lf 15235375299)) (node (lf 123710025162911) (lf 1103464382010146836) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211569) (lf 107763280150566) (lf 3211569) (lf 3211569))) (node (node (lf 94569074278532) (lf 102258474123288) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698504387) (lf 1080990361923141684) (lf 14698504387) (lf 14698504387)) (node (lf 13208400242012121219110) (lf 7969660047360073564168) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539301)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 1333091880732508196) (lf 1080966172666970136) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8707854107422429315212) (lf 8486421110491804434490) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040681643) (lf 90169080578056) (lf 16040681643) (lf 16040681643))) (node (node (lf 13758505101) (lf 837764092583575563) (lf 13758505101) (lf 13758505101)) (node (lf 106114751783085) (lf 116553870114856) (lf 106114751783085) (lf 106114751783085)) (node (lf 46734814781461) (lf 8855446067257749012544) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007267) (lf 12349243412) (lf 2007267) (lf 2007267))) (node (node (lf 14295408773) (lf 981886979388424203) (lf 14295408773) (lf 14295408773)) (node (lf 11732696719620923932718) (lf 8855274919476792344620) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 1794139) (lf 8412724223781565628506) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 8191246169420499304480) (lf 3178761) (lf 3178761))) (node (node (lf 12819112095) (lf 1035947767908483083) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289221) (lf 1026926274868150324) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457315920) (lf 1103475378200330276) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227975) (lf 12752191550) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 105562176487435) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 1144026463994478616) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 9150548933142830039098) (lf 13893198023) (lf 13893198023)) (node (lf 15906480301) (lf 122054918258696) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302663) (lf 1144008871808172043) (lf 1302663) (lf 1302663)) (node (lf 1466531) (lf 1116994970222805032) (lf 1466531) (lf 1466531)) (node (lf 52232775721031) (lf 8855392030659290234956) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 7674593214670058078230) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945346069) (lf 1144016568994218042) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114325167) (lf 8486421102795223040044) (lf 17114325167) (lf 17114325167)) (node (lf 999920078253867162) (lf 9150621011627589025888) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195157) (lf 93469494558756) (lf 3195157) (lf 3195157))) (node (node (lf 15100813471) (lf 1117018059967332363) (lf 15100813471) (lf 15100813471)) (node (lf 127008023044291) (lf 1008922871206674484) (lf 127008023044291) (lf 127008023044291)) (node (lf 6778806339) (lf 1103496269726875696) (lf 6778806339) (lf 6778806339)) (node (lf 3391829) (lf 114362363281476) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 117653515730951) (lf 73735) (lf 73735)) (node (lf 1062946280693907620) (lf 1035947767908483096) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178595533) (lf 9150666026733141884986) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735783) (lf 7674611223571009454092) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5436088337) (lf 119855827861556) (lf 5436088337) (lf 5436088337)) (node (lf 12819259559) (lf 1035944469373550632) (lf 12819259559) (lf 12819259559)) (node (lf 122609976631447) (lf 8855401042256591503444) (lf 122609976631447) (lf 122609976631447)) (node (lf 25233924214) (lf 118757322850326) (lf 25233924214) (lf 25233924214))) (node (node (lf 12550627475) (lf 1026926277217255488) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 9371909854331165917228) (lf 1597507) (lf 1597507)) (node (lf 69825498701911) (lf 1103475376321282056) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211559) (lf 8781559996377811468324) (lf 3211559) (lf 3211559))) (node (node (lf 11476983971) (lf 94561490010136) (lf 11476983971) (lf 11476983971)) (node (lf 118761216065672) (lf 1080983764853276724) (lf 118761216065672) (lf 118761216065672)) (node (lf 195719848296484) (lf 16443441240) (lf 195719848296484) (lf 195719848296484)) (lf 3342687))) (node (node (node (lf 1138699) (lf 94567328481320) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 94561490010152) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 9371900858127027437632) (lf 6107603027) (lf 6107603027)) (node (lf 202317723467824) (lf 828750302298767380) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10134659219) (lf 136347495333899) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 954857684640104492) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882073) (lf 8412697199984778100822) (lf 66526426882073) (lf 66526426882073)) (node (lf 1720444884563509310) (lf 6493992592248802672672) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 120957017735308) (lf 1035944469373550603) (lf 120957017735308) (lf 120957017735308)) (node (lf 55531042021443) (lf 864793387331960884) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202699612375) (lf 1103500665894404116) (lf 140202699612375) (lf 140202699612375)) (node (lf 3506485) (lf 8191327237512327004198) (lf 3506485) (lf 3506485))) (node (node (lf 1026915284114751620) (lf 117653515960344) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 1144046255204073524) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941383) (lf 6493929528659879837704) (lf 135805726941383) (lf 135805726941383)) (lf 3457383))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 286725) (lf 286725)) (node (lf 10846892702916925472774) (lf 131948911951896) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1495237412451287052) (lf 8043645209526441345082) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1108016365720846502) (lf 82472499068936) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155211) (lf 105562176487464) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 963864884028997672) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 8855401031261475225664) (lf 14698586323) (lf 14698586323)) (node (lf 1085498367919390896) (lf 6125057704176870785044) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013723795) (lf 864793392096739386) (lf 12013723795) (lf 12013723795)) (node (lf 855786745484361882) (lf 1035922479140732972) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709622509781) (lf 8412724221582542372950) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204243140798) (lf 8191093047033168429088) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2214846487) (lf 1008923973335646294) (lf 2214846487) (lf 2214846487)) (node (lf 14295802051) (lf 1008908577555300404) (lf 14295802051) (lf 14295802051)) (node (lf 140202699579551) (lf 16442900502) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309887) (lf 96768432144426) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 963875879145439256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 8265096210403906191418) (lf 6376005711) (lf 6376005711)) (node (lf 129757540335786) (lf 96766150443016) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 13758734477) (lf 963864887317676076) (lf 13758734477) (lf 13758734477)) (node (lf 132503030833297) (lf 126450682724392) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531272257522401300) (lf 9150611986836148224064) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023603) (lf 114359142055956) (lf 2023603) (lf 2023603))) (node (node (lf 10256524826167014998022) (lf 1008908580441292858) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200686117051) (lf 7896071249239915102252) (lf 140200686117051) (lf 140200686117051)) (node (lf 12765570287405265141786) (lf 8486529214475047567450) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178765) (lf 8191327234213792120864) (lf 3178765) (lf 3178765))) (node (node (lf 12819095703) (lf 1117012563684425818) (lf 12819095703) (lf 12819095703)) (node (lf 56630687883331) (lf 954875276826345524) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025179345) (lf 1103500666968145956) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195211) (lf 13557497930) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000343173) (lf 94560952975371) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 1080980466318344216) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 9371927876426256826426) (lf 16040845519) (lf 16040845519)) (node (lf 69826572574767) (lf 6272586616372495335436) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1695919) (lf 105562176487476) (lf 1695919) (lf 1695919)) (node (lf 29140480991253) (lf 1008911876090232872) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151174) (lf 9150593979034708475980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 972878684648833046) (lf 16712130791) (lf 16712130791))) (node (node (lf 48930482233365) (lf 954868683179196480) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738356162593) (lf 8043735273822407524396) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853197) (lf 8855473108646722584676) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 12349374500) (lf 3326231) (lf 3326231))) (node (node (lf 123708011454609) (lf 1117024658043895920) (lf 123708011454609) (lf 123708011454609)) (node (lf 14564335815) (lf 1144030862041055284) (lf 14564335815) (lf 14564335815)) (node (lf 15369789603) (lf 134704134553680) (lf 15369789603) (lf 15369789603)) (node (lf 3408215) (lf 8781650087062056714310) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1237127) (lf 123151744958475) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 1080987063388209176) (lf 3288719399) (lf 3288719399)) (node (lf 16174948557) (lf 8265060184905422045248) (lf 16174948557) (lf 16174948557)) (node (lf 16040911055) (lf 12349177868) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 123154631229492) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974287270038) (lf 1117010363385823272) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 8191327264458147414166) (lf 8486511196778003169364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905708437688) (lf 7674611231267590848538) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10805797013) (lf 1080969471201902603) (lf 10805797013) (lf 10805797013)) (node (lf 13624713411) (lf 9150566939844758159404) (lf 13624713411) (lf 13624713411)) (node (lf 105785658223678075989245982) (lf 16442785800) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162411) (lf 122056797306916) (lf 3162411) (lf 3162411))) (node (node (lf 1351717) (lf 963864884028997656) (lf 1351717) (lf 1351717)) (node (lf 12175256455500754599946) (lf 1080987063388209204) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1099004218327990436) (lf 5903624711100845686792) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490145)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 918836583665713176) (lf 15503515811) (lf 15503515811)) (node (lf 121509793849541) (lf 8855301948771138011194) (lf 121509793849541) (lf 121509793849541)) (node (lf 9076870067985174806694) (lf 828750301493461000) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 125353386082344) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 1035922479140667432) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134467) (lf 8412697187890150195264) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 90169885884436) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 954865381221548039) (lf 1220629) (lf 1220629)) (node (lf 532533) (lf 7084387488397454164012) (lf 532533) (lf 532533)) (node (lf 136904298930391) (lf 8855464093750886432854) (lf 136904298930391) (lf 136904298930391)) (node (lf 3187075) (lf 7674593220167616217120) (lf 3187075) (lf 3187075))) (node (node (lf 4228112411) (lf 1035945568885194763) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 1116994970222805044) (lf 125908377182403) (lf 125908377182403)) (node (lf 9371954918371161129118) (lf 1103492969715548186) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522881) (lf 12349472816) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102815948431523) (lf 1035933474257109016) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 9150539925943575281722) (lf 6375989319) (lf 6375989319)) (node (lf 1941709) (lf 8191246156226359771144) (lf 1941709) (lf 1941709))) (node (node (lf 1187975) (lf 1008900880973791243) (lf 1187975) (lf 1187975)) (node (lf 1080961229026328720) (lf 864793387331960872) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311307415701) (lf 9371981922920320254016) (lf 119311307415701) (lf 119311307415701)) (node (lf 1108019663920054450) (lf 828750302432985110) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256777031044682629126) (lf 1035930177937129530) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140200686117039) (lf 8486367059599694495788) (lf 140200686117039) (lf 140200686117039)) (node (lf 121510733439179) (lf 9372026973210245202010) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293453) (lf 7010510435711887654948) (lf 3293453) (lf 3293453))) (node (node (lf 53328528793625) (lf 1035951066443415563) (lf 53328528793625) (lf 53328528793625)) (node (lf 12027736550504384708614) (lf 1026932871938015284) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123709622460577) (lf 16443031590) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440973) (lf 14899675230) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074117765) (lf 9328558104) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 1008923970718318616) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 9150593969139103825978) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503584177088541343790) (lf 7674566187574735667212) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 2214731789) (lf 112155286732811) (lf 2214731789) (lf 2214731789)) (node (lf 12416606375) (lf 981896874993221672) (lf 12416606375) (lf 12416606375)) (node (lf 119311441748167) (lf 8855473095452583051340) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 8191246163922941165590) (lf 17114783959) (lf 17114783959))) (node (node (lf 10330573015638421438472) (lf 963875879145439243) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115691389089) (lf 8855392013067104190508) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843421) (lf 9372026978707803340900) (lf 1843421) (lf 1843421)) (node (lf 3277083) (lf 8191210142822503530532) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 3489988632) (lf 2886000675) (lf 2886000675)) (node (lf 14027366537) (lf 1035945568885194804) (lf 14027366537) (lf 14027366537)) (node (lf 1859779) (lf 16443277380) (lf 1859779) (lf 1859779)) (node (lf 3359067) (lf 8191327260602071187536) (lf 3359067) (lf 3359067)))) (node (node (node (lf 22541666164741) (lf 126450682494987) (lf 22541666164741) (lf 22541666164741)) (node (lf 4228243499) (lf 1117018059967332376) (lf 4228243499) (lf 4228243499)) (node (lf 16175079633) (lf 7896161332227578953792) (lf 16175079633) (lf 16175079633)) (node (lf 140203773452495) (lf 6493929535256949604372) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879587985) (lf 126452897726516) (lf 11879587985) (lf 11879587985)) (node (lf 16711688377) (lf 1117015860944044072) (lf 16711688377) (lf 16711688377)) (node (lf 9076798001593970114710) (lf 8486529211176512684116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007261) (lf 12349292570) (lf 2007261) (lf 2007261))) (node (node (lf 14832328853) (lf 1144019866924613643) (lf 14832328853) (lf 14832328853)) (node (lf 14161600707) (lf 9371954890327439704108) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195679) (lf 1103478675124649996) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440941) (lf 96768163708966) (lf 3440941) (lf 3440941))) (node (node (lf 55528894341157) (lf 1080958476085461016) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698520779) (lf 1080989262411497524) (lf 14698520779) (lf 14698520779)) (node (lf 61029808365639) (lf 828743704423596040) (lf 61029808365639) (lf 61029808365639)) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 1008908577555300376) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 8043699252721969889338) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906463915) (lf 87970057289736) (lf 15906463915) (lf 15906463915))) (node (node (lf 9731940485) (lf 94561490010123) (lf 9731940485) (lf 9731940485)) (node (lf 62125695639569) (lf 102258474123304) (lf 62125695639569) (lf 62125695639569)) (node (lf 8043744303020015894674) (lf 9371927879724791709760) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 679987) (lf 891813891221798932) (lf 679987) (lf 679987))) (node (node (lf 10182836929063844724740) (lf 963872580610506763) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823350956091) (lf 8043618180232095678508) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711885013) (lf 9150666042126304673878) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 972878685319921696) (lf 3482023) (lf 3482023))) (node (node (lf 6375858207) (lf 1008926172358901850) (lf 6375858207) (lf 6375858207)) (node (lf 15369674949) (lf 963875879145439284) (lf 15369674949) (lf 15369674949)) (node (lf 53332690018337) (lf 134702523744288) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227973) (lf 114361021104176) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 12550758563) (lf 963882476215304216) (lf 12550758563) (lf 12550758563)) (node (lf 14027448519) (lf 8412679170193105797178) (lf 14027448519) (lf 14027448519)) (node (lf 16175177901) (lf 114358336749576) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302667) (lf 1035922479140667403) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 1008908577555300392) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 7896161338824648720460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 87970996813846) (lf 2023543) (lf 2023543))) (node (node (lf 963857191810515078) (lf 1116994971229945914) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17114325179) (lf 7896125292435443646508) (lf 17114325179) (lf 17114325179)) (node (lf 122610245001371) (lf 9150612004428334268512) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 91270471270436) (lf 3260687) (lf 3260687))) (node (node (lf 10625756950164884619280) (lf 1117015860944044043) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14430101703) (lf 1144026463994478644) (lf 14430101703) (lf 14430101703)) (node (lf 1013430876934635680) (lf 1103486374122078256) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244369) (lf 7969930293024530235454) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221798021) (lf 105562176487448) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 1144031961552699416) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716465226540220432) (lf 9150611983537613340730) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 17114734831) (lf 8781388846397831544844) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473609) (lf 116553870114827) (lf 3288473609) (lf 3288473609)) (node (lf 12416508055) (lf 981901273039798312) (lf 12416508055) (lf 12416508055)) (node (lf 119311441649815) (lf 9372062994310682837068) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023639) (lf 8191291199919214952470) (lf 2023639) (lf 2023639))) (node (node (lf 10671579283) (lf 981890281211904064) (lf 10671579283) (lf 10671579283)) (node (lf 106115624272032) (lf 8412679162496524402732) (lf 106115624272032) (lf 106115624272032)) (node (lf 1826911) (lf 1103466580228128776) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 8191246171619522560036) (lf 3244321) (lf 3244321))) (node (node (lf 11476967587) (lf 125351036780568) (lf 11476967587) (lf 11476967587)) (node (lf 972891882010476680) (lf 1008926169741606964) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 195719848542244) (lf 1103500669920936016) (lf 195719848542244) (lf 195719848542244)) (node (lf 3490139) (lf 130856380121176) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740061023700435124228) (lf 139646432641031) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879702699) (lf 1117024657037197336) (lf 11879702699) (lf 11879702699)) (node (lf 8855446076609906966672) (lf 8486457142587358347328) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856716849) (lf 8191029990041315360788) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 131950724382772) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 837764092583641132) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106603545) (lf 9371981933915436531796) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826438225983) (lf 8191291202118238208026) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14832377997) (lf 1144026463994478603) (lf 14832377997) (lf 14832377997)) (node (lf 8338874188302428700867) (lf 9371972904725949218860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202833862863) (lf 1103472078591655956) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309873) (lf 8191246172719034187814) (lf 3309873) (lf 3309873))) (node (node (lf 125355869642914) (lf 105557411659800) (lf 125355869642914) (lf 125355869642914)) (node (lf 8043708269824413548682) (lf 1117019159478976564) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407143526599) (lf 8191020976244990836744) (lf 131407143526599) (lf 131407143526599)) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 1333088032240467976) (lf 1116994970222805016) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8707854109071898083468) (lf 9150503897146556252218) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15235375275) (lf 828753600028393480) (lf 15235375275) (lf 15235375275))) (node (node (lf 112711552868493) (lf 837764098019508268) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849709) (lf 117653515960360) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933972254741) (lf 9150593972437638709312) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007251) (lf 8191246162823429537812) (lf 2007251) (lf 2007251))) (node (node (lf 116558232961156) (lf 981886982677020730) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732696719620923834398) (lf 9150422824656682041388) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1558297154224275530) (lf 8486511200076538052698) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 108862389141536) (lf 3211529) (lf 3211529))) (node (node (lf 14966595743) (lf 1080983766396960858) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 1035933474257109044) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457315872) (lf 1103478676735262756) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260743) (lf 13154844740) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 117656804573195) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 963886874261880856) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 8412697184591615311930) (lf 14966972619) (lf 14966972619)) (node (lf 1957999) (lf 8781650052977196253192) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 102263641554996) (lf 1433735) (lf 1433735)) (node (lf 1466515) (lf 1144016568389681192) (lf 1466515) (lf 1466515)) (node (lf 52232775720983) (lf 9150539935839179931724) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800679) (lf 8191102048734865047574) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143619768329) (lf 1144016568389681163) (lf 18143619768329) (lf 18143619768329)) (node (lf 17114325151) (lf 8855355984270085161004) (lf 17114325151) (lf 17114325151)) (node (lf 999920078253801626) (lf 9371981940512506298464) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227925) (lf 828759099465662500) (lf 3227925) (lf 3227925))) (node (node (lf 123708011454623) (lf 1080990361923141643) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486466157489704943750) (lf 1026937269984591924) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778806307) (lf 1103500667773452336) (lf 6778806307) (lf 6778806307)) (node (lf 3424597) (lf 114362497499206) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 117656804573208) (lf 188423) (lf 188423)) (node (lf 1062946280693907596) (lf 1117012562409111576) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101206735) (lf 9372062984415078187066) (lf 15101206735) (lf 15101206735)) (node (lf 132507192058031) (lf 8191120057635816423436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5436219409) (lf 119852807651339) (lf 5436219409) (lf 5436219409)) (node (lf 12013854871) (lf 1117009263874179112) (lf 12013854871) (lf 12013854871)) (node (lf 118211661586583) (lf 9150548947436481200212) (lf 118211661586583) (lf 118211661586583)) (node (lf 206716307161176) (lf 122055857782806) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14698111123) (lf 1026926274868150283) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 8265123224305089069100) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701903) (lf 134702523547656) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227943) (lf 7969930278730879074340) (lf 3227943) (lf 3227943))) (node (node (lf 12013854883) (lf 837764092583575576) (lf 12013854883) (lf 12013854883)) (node (lf 118761216049288) (lf 1117012562409111604) (lf 118761216049288) (lf 118761216049288)) (node (lf 125909316706469) (lf 1103512765085892696) (lf 125909316706469) (lf 125909316706469)) (lf 3375457))) (node (node (node (lf 106507) (lf 9060122664) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 837764092583575592) (lf 11745452199) (lf 11745452199)) (node (lf 5704933395) (lf 8043744292016778559552) (lf 5704933395) (lf 5704933395)) (node (lf 132507192107185) (lf 7674566191972782178324) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403094675) (lf 136348770959412) (lf 10403094675) (lf 10403094675)) (node (lf 104466155454634) (lf 963864884029063212) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769429) (lf 8486484176279750525014) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884026638398) (lf 7010501426313609642016) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 120956615032972) (lf 1117009264881107028) (lf 120956615032972) (lf 120956615032972)) (node (lf 55531042086981) (lf 918836583665713204) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245099679) (lf 16442884116) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522869) (lf 122056931524646) (lf 3522869) (lf 3522869))) (node (node (lf 125355869642884) (lf 119852807651352) (lf 125355869642884) (lf 125355869642884)) (node (lf 42336231399437) (lf 1144050653250650164) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726941351) (lf 828744803935240200) (lf 135805726941351) (lf 135805726941351)) (lf 3260783))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 136347495333912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920055308) (lf 8265006138411358617658) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1071983720075411622) (lf 6051252706886319079432) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1269899) (lf 116557292929064) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 981879282806915112) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 9150548936441364922432) (lf 14295916739) (lf 14295916739)) (node (lf 132507124760752) (lf 6493992585651732906004) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161207443) (lf 864793387331960843) (lf 14161207443) (lf 14161207443)) (node (lf 532539) (lf 1080958476085526572) (lf 532539) (lf 532539)) (node (lf 14564384981) (lf 8855446079352376918102) (lf 14564384981) (lf 14564384981)) (node (lf 140203706269886) (lf 90170691190816) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 4228128799) (lf 1026938371845161046) (lf 4228128799) (lf 4228128799)) (node (lf 15369543875) (lf 1026922976333217844) (lf 15369543875) (lf 15369543875)) (node (lf 9371954918371161194702) (lf 1103475377529241626) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326271) (lf 12349423658) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 10994466657705893576714) (lf 981890277923356696) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 8412670162993851039802) (lf 7449747535) (lf 7449747535)) (node (lf 130857051963562) (lf 891813890416492552) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 7527046280383705464964) (lf 963864884028997643) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607889) (lf 131948911951912) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311307530437) (lf 9371972915721065496640) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 8191327227616722354196) (lf 1859795) (lf 1859795))) (node (node (lf 84023517438318590189256710) (lf 1026922976333217799) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953575599) (lf 8043645201829859950636) (lf 12953575599) (lf 12953575599)) (node (lf 122610379350227) (lf 9371972930014716657754) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195149) (lf 118757993938976) (lf 3195149) (lf 3195149))) (node (node (lf 14966579351) (lf 1144034161180262490) (lf 14966579351) (lf 14966579351)) (node (lf 56630687948871) (lf 963882476215304244) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025179297) (lf 1103503965503078436) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244363) (lf 13960151120) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074084997) (lf 3489857543) (lf 11074084997) (lf 11074084997)) (node (lf 11068262641749675245580) (lf 1117009263874179096) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 8412724206189379584058) (lf 1712209) (lf 1712209)) (node (lf 69826438291535) (lf 7453178237092054122508) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7600842271574581133446) (lf 105557411659787) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557072917) (lf 1026926274868150312) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151126) (lf 8486529206778466173004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 999900282413105174) (lf 16712130775) (lf 16712130775))) (node (node (lf 48929945329673) (lf 954868679756480523) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362477601) (lf 8265096202707324796972) (lf 4362477601) (lf 4362477601)) (node (lf 1810651) (lf 9150621013826612281444) (lf 1810651) (lf 1810651)) (node (lf 3424537) (lf 7305766427282834440228) (lf 3424537) (lf 3424537))) (node (node (lf 1008911880453079184) (lf 1144050653854679160) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14027382921) (lf 981902372551442484) (lf 14027382921) (lf 14027382921)) (node (lf 1892579) (lf 134704671424600) (lf 1892579) (lf 1892579)) (node (lf 3424599) (lf 130855172161606) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1368199) (lf 125353386082328) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 1117015860944044056) (lf 4228259887) (lf 4228259887)) (node (lf 14027432081) (lf 8486421113790339317824) (lf 14027432081) (lf 14027432081)) (node (lf 16040911023) (lf 8191291194421656813580) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715081) (lf 125353386082356) (lf 10805715081) (lf 10805715081)) (node (lf 1107986675349635222) (lf 1026940568519524392) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076798002144061571222) (lf 8855446078252865290324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531563521802424) (lf 8191120065332397817882) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805797005) (lf 1116998269764829248) (lf 10805797005) (lf 10805797005)) (node (lf 14161584323) (lf 9371927868729675431980) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195735) (lf 1103466580496564236) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309867) (lf 8781650068370359042084) (lf 3309867) (lf 3309867))) (node (node (lf 29140078370853) (lf 1008900880973791256) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410416455883) (lf 1117015860944044084) (lf 120410416455883) (lf 120410416455883)) (node (lf 9003074083391570215076) (lf 6051198663690790535176) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 954865381221548056) (lf 15503581351) (lf 15503581351)) (node (lf 112713566560397) (lf 9150449853951027707962) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960227) (lf 7674566185375712411656) (lf 16040960227) (lf 16040960227))) (node (node (lf 9887652990688889487364) (lf 125353654517800) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695672361) (lf 1080958476085461032) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134419) (lf 8486484164185122619456) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 6494001592850987663380) (lf 974899) (lf 974899))) (node (node (lf 29138736029715) (lf 954865384644313146) (lf 29138736029715) (lf 29138736029715)) (node (lf 532525) (lf 7527109346167288709164) (lf 532525) (lf 532525)) (node (lf 16711885015) (lf 9150611998930776129622) (lf 16711885015) (lf 16711885015)) (node (lf 3195139) (lf 91270202834976) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 1080981567373705302) (lf 6375596059) (lf 6375596059)) (node (lf 14295867589) (lf 1144016568389681204) (lf 14295867589) (lf 14295867589)) (node (lf 9371954918370892693662) (lf 16442933274) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3547567) (lf 7674701315354766327856) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 11611234467) (lf 1080969471201902616) (lf 11611234467) (lf 11611234467)) (node (lf 7449731143) (lf 9371900854828492554298) (lf 7449731143) (lf 7449731143)) (node (lf 1941677) (lf 108860778528776) (lf 1941677) (lf 1941677))) (node (node (lf 1302673) (lf 1026915279751708679) (lf 1302673) (lf 1302673)) (node (lf 8855301943827497320592) (lf 918836583665713192) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9003002018649834406084) (lf 9150666030031676768320) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2040053) (lf 7674566193072293806102) (lf 2040053) (lf 2040053))) (node (node (lf 10671546515) (lf 1035930175722176523) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117023) (lf 8855301941074556616748) (lf 140200686117023) (lf 140200686117023)) (node (lf 121510733373595) (lf 9372063002007264231514) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162383) (lf 7453232293481722200100) (lf 3162383) (lf 3162383))) (node (node (lf 53328528744465) (lf 1035951068926492768) (lf 53328528744465) (lf 53328528744465)) (node (lf 12027736550504854511622) (lf 1035940071326974004) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1013431976714764496) (lf 1103478677137915946) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457357) (lf 15973417070) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 102263641554968) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 1026938369496236056) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395921) (lf 9371954898024021098554) (lf 53331750395921) (lf 53331750395921)) (node (lf 110621361578709332299202606) (lf 6125057699778824273932) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288473613) (lf 112159514787892) (lf 3288473613) (lf 3288473613)) (node (lf 12416606359) (lf 1026932871938015272) (lf 12416606359) (lf 12416606359)) (node (lf 119311441748119) (lf 9150621000632472748108) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089207) (lf 108861718052886) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 963875882702389312) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 9150539918246993887276) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832804045) (lf 9372063007504822370404) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 8781505953182282924068) (lf 3293467) (lf 3293467))) (node (node (lf 3422871587) (lf 102258474024984) (lf 3422871587) (lf 3422871587)) (node (lf 14564237449) (lf 1080981565829988404) (lf 14564237449) (lf 14564237449)) (node (lf 1859747) (lf 1103500669249847366) (lf 1859747) (lf 1859747)) (node (lf 3391835) (lf 118761215164496) (lf 3391835) (lf 3391835)))) (node (node (node (lf 22541666230281) (lf 131950455947288) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228243495) (lf 1144039658134208536) (lf 4228243495) (lf 4228243495)) (node (lf 15101206673) (lf 8043735284817523802176) (lf 15101206673) (lf 15101206673)) (node (lf 140203773452463) (lf 828744804740546580) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14027071633) (lf 126450682724363) (lf 14027071633) (lf 14027071633)) (node (lf 16644571321) (lf 1035953265466703912) (lf 16644571321) (lf 16644571321)) (node (lf 1777753) (lf 8855464092651374805076) (lf 1777753) (lf 1777753)) (node (lf 1941725) (lf 7674701303260138422298) (lf 1941725) (lf 1941725))) (node (node (lf 14832328845) (lf 1144019867797536832) (lf 14832328845) (lf 14832328845)) (node (lf 15235342531) (lf 8486529189186280128556) (lf 15235342531) (lf 15235342531)) (node (lf 123710025162959) (lf 134702523580428) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522861) (lf 12349390886) (lf 3522861) (lf 3522861))) (node (node (lf 125905692565667) (lf 1116987273641295896) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198019) (lf 1117018059967332404) (lf 13893198019) (lf 13893198019)) (node (lf 61029808136231) (lf 7305577260705321746440) (lf 61029808136231) (lf 61029808136231)) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 1026922976333217816) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132676) (lf 8265060181606887161914) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040878283) (lf 828752500516749320) (lf 16040878283) (lf 16040878283))) (node (node (lf 112709673787525) (lf 94567328546860) (lf 112709673787525) (lf 112709673787525)) (node (lf 91880723694654925561987088) (lf 105557411659816) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 8412724209487914467392) (lf 1744981) (lf 1744981)) (node (lf 1666396739890462770) (lf 972878684514615316) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10182981044251920580612) (lf 981886979388424199) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823216705567) (lf 8264979109117012951084) (lf 69823216705567) (lf 69823216705567)) (node (lf 16711950553) (lf 9372026971011221946454) (lf 16711950553) (lf 16711950553)) (node (lf 3514795) (lf 12349341728) (lf 3514795) (lf 3514795))) (node (node (lf 10805829787) (lf 1026940568519524363) (lf 10805829787) (lf 10805829787)) (node (lf 14295801989) (lf 981890277923356724) (lf 14295801989) (lf 14295801989)) (node (lf 53332689952801) (lf 16442982432) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162439) (lf 8191327243009885143088) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 1035940071326973976) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966989007) (lf 8486466146488078221370) (lf 14966989007) (lf 14966989007)) (node (lf 15906676941) (lf 8191327221019652587528) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433739) (lf 1080958476085461003) (lf 1433739) (lf 1433739)) (node (lf 3557187603) (lf 1026922976333217832) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834291348) (lf 8265096220299510841420) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523817079) (lf 7674584207470803320854) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619768341) (lf 1116994970222805003) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200551866543) (lf 8043699245025388494892) (lf 140200551866543) (lf 140200551866543)) (node (lf 120410684874907) (lf 9371972933313251541088) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 8781397866791225835556) (lf 3293455) (lf 3293455))) (node (node (lf 10625756967207516225552) (lf 1144037459715145824) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15503843527) (lf 963886874261880884) (lf 15503843527) (lf 15503843527)) (node (lf 1859683) (lf 1103489672657010736) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 118760007204926) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7231862348606289805445) (lf 105562444922904) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 1008926169741606936) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078771728) (lf 9371972912422530613306) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194319) (lf 7674593209172499939340) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957257) (lf 117656804573236) (lf 5435957257) (lf 5435957257)) (node (lf 16577405095) (lf 1008922871206674472) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415255) (lf 8265105231896812109908) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 114359276273686) (lf 2039929) (lf 2039929))) (node (node (lf 12550660251) (lf 1008911878707740736) (lf 12550660251) (lf 12550660251)) (node (lf 106115624206496) (lf 8486466138791496826924) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332690034775) (lf 1103469878763061256) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 8191264186018032074788) (lf 3277089) (lf 3277089))) (node (node (lf 12013838499) (lf 136347495235608) (lf 12013838499) (lf 12013838499)) (node (lf 114362498449544) (lf 1026940568519524404) (lf 114362498449544) (lf 114362498449544)) (node (lf 1603336999258325028) (lf 16443375696) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162463) (lf 130856782774366) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9731907717) (lf 139647037456408) (lf 9731907717) (lf 9731907717)) (node (lf 11879702695) (lf 1144046255204073496) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 8855392024062220468288) (lf 1728595) (lf 1728595)) (node (lf 202317723713616) (lf 82473304375316) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1812111379) (lf 136347495333895) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 864785690750517292) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769431) (lf 9150666041026793046100) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563640414) (lf 118757591285786) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 87971266199692) (lf 963886877550231636) (lf 87971266199692) (lf 87971266199692)) (node (lf 1613893) (lf 9150620983040286703660) (lf 1613893) (lf 1613893)) (node (lf 140202833862815) (lf 1103478675661520916) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391797) (lf 7969930279830390702118) (lf 3391797) (lf 3391797))) (node (node (lf 1026915284114751620) (lf 112155286732824) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 1144040757645852724) (lf 1679437) (lf 1679437)) (node (lf 131407143526567) (lf 81372987424776) (lf 131407143526567) (lf 131407143526567)) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 1333091880732508168) (lf 1144016568389681176) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1695823) (lf 9371864826031473524794) (lf 1695823) (lf 1695823)) (node (lf 130857723248842) (lf 8191102041038283653128) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 11610988677) (lf 864785690750451723) (lf 11610988677) (lf 11610988677)) (node (lf 132504104607919) (lf 119852807651368) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531272257522516036) (lf 9371954901322555981888) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007219) (lf 108861583835156) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 1008908577555300359) (lf 1237015) (lf 1237015)) (node (lf 12953575611) (lf 9371783753541599313964) (lf 12953575611) (lf 12953575611)) (node (lf 1558297154224275482) (lf 8855446081551400173658) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 7969930276531855818784) (lf 3227913) (lf 3227913))) (node (node (lf 10671579287) (lf 1080983766665396314) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 1080969471201902644) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457250336) (lf 134702523777060) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293511) (lf 972886383511928902) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 126452897726475) (lf 4630683653) (lf 4630683653)) (node (lf 3020251173) (lf 1008922871206674456) (lf 3020251173) (lf 3020251173)) (node (lf 16040714443) (lf 8486484160886587736122) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574823) (lf 130851011411976) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695879) (lf 102258474123275) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 954868679756480552) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 9371900864724097204300) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 93468555034646) (lf 8523800663) (lf 8523800663))) (node (node (lf 48930482233367) (lf 918839886160166976) (lf 48930482233367) (lf 48930482233367)) (node (lf 9371810785588751483038) (lf 9150503889449974857772) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 990912328639266970) (lf 9150666047623862812768) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162391) (lf 7453277329477995986980) (lf 3162391) (lf 3162391))) (node (node (lf 12953329809) (lf 1117019160485757030) (lf 12953329809) (lf 12953329809)) (node (lf 14027382981) (lf 1035944469373550644) (lf 14027382981) (lf 14027382981)) (node (lf 15504023779) (lf 16443113520) (lf 15504023779) (lf 15504023779)) (node (lf 3473749) (lf 8191327255104513048646) (lf 3473749) (lf 3473749)))) (node (node (node (lf 319495) (lf 117653515730955) (lf 319495) (lf 319495)) (node (lf 1062944631225090188) (lf 1144034160575987736) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174948559) (lf 7822338327135587500096) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735759) (lf 93467883945996) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9731940489) (lf 119856096297012) (lf 9731940489) (lf 9731940489)) (node (lf 12819161239) (lf 1008923970718318632) (lf 12819161239) (lf 12819161239)) (node (lf 122609976533143) (lf 9371909876321398472788) (lf 122609976533143) (lf 122609976533143)) (node (lf 25233924184) (lf 130851950936086) (lf 25233924184) (lf 25233924184))) (node (node (lf 14698373275) (lf 1035933476472012864) (lf 14698373275) (lf 14698373275)) (node (lf 5033730115) (lf 8412697176895033917484) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701855) (lf 1103486371437723656) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260711) (lf 8191291207615796346916) (lf 3260711) (lf 3260711))) (node (node (lf 15235080355) (lf 864785690750451736) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 1144034160575987764) (lf 1663051) (lf 1663051)) (node (lf 130307497435301) (lf 16443490398) (lf 130307497435301) (lf 130307497435301)) (lf 3408225))) (node (node (node (lf 221195) (lf 3489988619) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 864785690750451752) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 8265105220901695832128) (lf 6107619411) (lf 6107619411)) (node (lf 132507057660081) (lf 7969714097152671875092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013707411) (lf 139646432870407) (lf 12013707411) (lf 12013707411)) (node (lf 104466155454618) (lf 981879282806980652) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287332377) (lf 8855419057754612645974) (lf 53332287332377) (lf 53332287332377)) (node (lf 140203773386943) (lf 7305649331493499338784) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120957017686156) (lf 1117009263874179083) (lf 120957017686156) (lf 120957017686156)) (node (lf 55531042021381) (lf 954865381221548084) (lf 55531042021381) (lf 55531042021381)) (node (lf 140202699612367) (lf 1103472078725873686) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211583) (lf 8781650069469870669862) (lf 3211583) (lf 3211583))) (node (node (lf 1368103) (lf 123151745187864) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 7527136375461634375738) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143297191) (lf 7674521149379438624776) (lf 131407143297191) (lf 131407143297191)) (lf 3285391))))) (node (node (node (node (node (lf 286739) (lf 3441009) (lf 286739) (lf 286739)) (node (lf 10847144904496058220550) (lf 139646432870424) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082885) (lf 8412580091001303466042) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108012517094375590) (lf 6125039683181291503624) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1400971) (lf 123154362794024) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 1008900880973791272) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 9371909865326282195008) (lf 14295916691) (lf 14295916691)) (node (lf 132506990543024) (lf 7010501419716539875348) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 12013756563) (lf 864793392365174842) (lf 12013756563) (lf 12013756563)) (node (lf 483381) (lf 1116987273641361452) (lf 483381) (lf 483381)) (node (lf 136903762043093) (lf 9150593984532266614870) (lf 136903762043093) (lf 136903762043093)) (node (lf 1148553160883421374) (lf 8781388857392947822624) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375612447) (lf 1026938369496236043) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 1035930175722176564) (lf 117111747289283) (lf 117111747289283)) (node (lf 8265145767599913156766) (lf 1103478676064174106) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3350935) (lf 114360618450986) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 1008911876090232856) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 8486457139288823463994) (lf 5302214727) (lf 5302214727)) (node (lf 1974509) (lf 972878683709308936) (lf 1974509) (lf 1974509))) (node (node (lf 81605370723245044590002182) (lf 981879282806915083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 136347495333928) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112149942421) (lf 8855473088855513284672) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 118757188632596) (lf 1859763) (lf 1859763))) (node (node (lf 10256777027746147745798) (lf 1026922978682372154) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953575583) (lf 8265006130714777223212) (lf 12953575583) (lf 12953575583)) (node (lf 122610379350219) (lf 8855473103149164445786) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244301) (lf 130852622024736) (lf 3244301) (lf 3244301))) (node (node (lf 14966841503) (lf 1026943869403299936) (lf 14966841503) (lf 14966841503)) (node (lf 12027664488512300269574) (lf 981896874993221684) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 123710025113761) (lf 16443015204) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375437) (lf 999917876880851032) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221568645) (lf 9060122648) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 1144030862041055256) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412365) (lf 8486511182484352008250) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291503) (lf 6051252709085342334988) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187857) (lf 105562444922932) (lf 1187857) (lf 1187857)) (node (lf 1387137825643986964) (lf 1080969471201902632) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038389123694614) (lf 9150611993433217990732) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2040055) (lf 12349259798) (lf 2040055) (lf 2040055))) (node (node (lf 48930482233353) (lf 954868683447631936) (lf 48930482233353) (lf 48930482233353)) (node (lf 1441187619047604256) (lf 8412670155297269645356) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101305045) (lf 9371981942711529554020) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 7453340379872779288612) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 1144050654123114616) (lf 2617548835) (lf 2617548835)) (node (lf 14564253833) (lf 1008923970718318644) (lf 14564253833) (lf 14564253833)) (node (lf 15504007363) (lf 2007224) (lf 15504007363) (lf 15504007363)) (node (lf 3473751) (lf 114362765934666) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1630343) (lf 125351036649483) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 1144037459110920216) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353741) (lf 9150503900445091135552) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718415) (lf 114358605185036) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456905) (lf 125351036878859) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974287171734) (lf 1144034160575987752) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076770979996205891734) (lf 9150593983432754987092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905573990584) (lf 7674638252865355120666) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14832378011) (lf 1116998268757737483) (lf 14832378011) (lf 14832378011)) (node (lf 15235326147) (lf 8412724198492798189612) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195727) (lf 1103472078054785036) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375405) (lf 130852890460196) (lf 3375405) (lf 3375405))) (node (node (lf 55528357437477) (lf 1026915279751708696) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893214411) (lf 1144037459110920244) (lf 13893214411) (lf 13893214411)) (node (lf 1099008066820014244) (lf 6124985639985762959368) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375461)))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 963872580610506776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849485) (lf 9371810782835944980538) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040960171) (lf 7969714090555602108424) (lf 16040960171) (lf 16040960171))) (node (node (lf 9887797105876965343236) (lf 136348502523944) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62126769446957) (lf 1116987273641295912) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 8855419045659984740416) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 91269397528596) (lf 811091) (lf 811091))) (node (node (lf 29138736029701) (lf 954865381221548043) (lf 29138736029701) (lf 29138736029701)) (node (lf 434221) (lf 7822257251347178405932) (lf 434221) (lf 434221)) (node (lf 15101272277) (lf 9371972927815693402198) (lf 15101272277) (lf 15101272277)) (node (lf 3227907) (lf 7674638256163890004000) (lf 3227907) (lf 3227907))) (node (node (lf 4228112407) (lf 1117010364392734806) (lf 4228112407) (lf 4228112407)) (node (lf 15369609413) (lf 918839882200645684) (lf 15369609413) (lf 15369609413)) (node (lf 9371950412022486253726) (lf 1103472079396962336) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3178821) (lf 8191246178216592326704) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 12550774955) (lf 1116998268757737496) (lf 12550774955) (lf 12550774955)) (node (lf 7449862223) (lf 8043744288718243676218) (lf 7449862223) (lf 7449862223)) (node (lf 16175177957) (lf 7969930263337716285448) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433745) (lf 1026915282100977708) (lf 1433745) (lf 1433745)) (node (lf 1080969475564880016) (lf 954865381221548072) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9003002018649834406036) (lf 9372026958916594040896) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007269) (lf 7969714098252183502870) (lf 2007269) (lf 2007269))) (node (node (lf 14429642899) (lf 1080966174210916410) (lf 14429642899) (lf 14429642899)) (node (lf 12819325103) (lf 9150449846254446313516) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 8486529217773582450784) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 7674593222366639472676) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293657) (lf 1080987064931844192) (lf 53330676293657) (lf 53330676293657)) (node (lf 13893165251) (lf 1080976068271767604) (lf 13893165251) (lf 13893165251)) (node (lf 1013431976714764448) (lf 1103500667370799146) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490125) (lf 107764890763326) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 102258473893899) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 1080981565829988376) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192721) (lf 8486529196882861523002) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503584176538181550126) (lf 7010501415318493364236) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5435957261) (lf 116553870114823) (lf 5435957261) (lf 5435957261)) (node (lf 12819308711) (lf 1144026463994478632) (lf 12819308711) (lf 12819308711)) (node (lf 122610110881991) (lf 9371981929517390020684) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 111060741341206) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404224882845061103626) (lf 981890280943468608) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115288670369) (lf 9371900847131911159852) (lf 106115288670369) (lf 106115288670369)) (node (lf 1810645) (lf 9372026979807314968678) (lf 1810645) (lf 1810645)) (node (lf 3178785) (lf 107763145932836) (lf 3178785) (lf 3178785))) (node (node (lf 6644097059) (lf 105557411561496) (lf 6644097059) (lf 6644097059)) (node (lf 14564335753) (lf 1117010363385823284) (lf 14564335753) (lf 14564335753)) (node (lf 1876069) (lf 16443293766) (lf 1876069) (lf 1876069)) (node (lf 3440987) (lf 122059750096976) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79790579942186610048679940) (lf 136348502523928) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449468967) (lf 1117019159478976536) (lf 7449468967) (lf 7449468967)) (node (lf 16174948497) (lf 8265096213702441074752) (lf 16174948497) (lf 16174948497)) (node (lf 9372026984762097385646) (lf 7674521155976508391444) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14027202705) (lf 131950455947316) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 1117018059967332392) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 9150611997831264501844) (lf 53332287348821) (lf 53332287348821)) (node (lf 16376496348) (lf 107762474844186) (lf 16376496348) (lf 16376496348))) (node (node (lf 10805747853) (lf 981896874993221643) (lf 10805747853) (lf 10805747853)) (node (lf 14161633475) (lf 8855464070661142249516) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862871) (lf 16442818572) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178801) (lf 104464745218086) (lf 3178801) (lf 3178801))) (node (node (lf 125905692565637) (lf 1144008871808172056) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698537163) (lf 1144039658134208564) (lf 14698537163) (lf 14698537163)) (node (lf 13208400242012121219142) (lf 7674512142180183867400) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506533)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 1035930175722176536) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132620) (lf 8412634134196832010298) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040878251) (lf 7231862342004387381256) (lf 16040878251) (lf 16040878251))) (node (node (lf 11611021453) (lf 837764097751072812) (lf 11611021453) (lf 11611021453)) (node (lf 91882494649641645491159056) (lf 112155286732840) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48933972369429) (lf 8486511185782886891584) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023669) (lf 999900282278887444) (lf 2023669) (lf 2023669))) (node (node (lf 14295408787) (lf 981886982408585274) (lf 14295408787) (lf 14295408787)) (node (lf 11732417495893935505438) (lf 8412553061706957799468) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1117015867454570708) (lf 9372062999808240975958) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3383707) (lf 7674701306558673305632) (lf 3383707) (lf 3383707))) (node (node (lf 10805829783) (lf 1035947770123173978) (lf 10805829783) (lf 10805829783)) (node (lf 15369543813) (lf 1008911876090232884) (lf 15369543813) (lf 15369543813)) (node (lf 53332287299617) (lf 1103473179177041956) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211591) (lf 130853695766576) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 1117004865827602456) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 8855401027962940342330) (lf 16040730831) (lf 16040730831)) (node (lf 15906676909) (lf 118756383326216) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695883) (lf 1116987273641295883) (lf 1695883) (lf 1695883)) (node (lf 1532083) (lf 1080966172666970152) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 8486457149184428113996) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 90170020102166) (lf 8121147495) (lf 8121147495))) (node (node (lf 13745439023113) (lf 1116994971498381370) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551866527) (lf 8265060173910305767468) (lf 140200551866527) (lf 140200551866527)) (node (lf 999920078253867210) (lf 8855473106447699329120) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326223) (lf 6494019616045590200356) (lf 3326223) (lf 3326223))) (node (node (lf 12953329823) (lf 1035953265466703883) (lf 12953329823) (lf 12953329823)) (node (lf 15503909063) (lf 981901273039798324) (lf 15503909063) (lf 15503909063)) (node (lf 6913040483) (lf 1103490772168654896) (lf 6913040483) (lf 6913040483)) (node (lf 3375445) (lf 108864805060676) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 116557292929048) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 1026940568519524376) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448525) (lf 9150620990736868098106) (lf 14027448525) (lf 14027448525)) (node (lf 16175194287) (lf 7453250294686092181516) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288604689) (lf 117653515960331) (lf 3288604689) (lf 3288604689)) (node (lf 16577405079) (lf 1026937269984591912) (lf 16577405079) (lf 16577405079)) (node (lf 122609976631495) (lf 8412679184486756958292) (lf 122609976631495) (lf 122609976631495)) (node (lf 206716307161176) (lf 8191327228716233981974) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14698143899) (lf 1008911876090232843) (lf 14698143899) (lf 14698143899)) (node (lf 106115221553312) (lf 8855401020266358947884) (lf 106115221553312) (lf 106115221553312)) (node (lf 69825498701915) (lf 1103472077786349576) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 111061680865316) (lf 3162407) (lf 3162407))) (node (node (lf 15235063971) (lf 139646432772120) (lf 15235063971) (lf 15235063971)) (node (lf 118760544960648) (lf 1035947767908483124) (lf 118760544960648) (lf 118760544960648)) (node (lf 1603336999258325028) (lf 1103503968992739416) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3318163))) (node (node (node (lf 79174032212100) (lf 94567060045864) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819243183) (lf 1144050653250650136) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 9150539929242110165056) (lf 5839167571) (lf 5839167571)) (node (lf 202317723713584) (lf 6051252713483388846100) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1812127763) (lf 136348502523956) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 918828887084269612) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348761) (lf 9372062998708729348180) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884563640382) (lf 6125057710773940551712) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 120957017735316) (lf 1008922873824018516) (lf 120957017735316) (lf 120957017735316)) (node (lf 55530505150531) (lf 9371981911925203976236) (lf 55530505150531) (lf 55530505150531)) (node (lf 122610245099727) (lf 134702523645972) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473717) (lf 114360350015526) (lf 3473717) (lf 3473717))) (node (node (lf 125355399856260) (lf 116553870114840) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921925) (lf 1117024657037197364) (lf 44535388921925) (lf 44535388921925)) (node (lf 127008828350631) (lf 5903633718300100444168) (lf 127008828350631) (lf 127008828350631)) (lf 3424615)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 1333091880732491784) (lf 918839882200645656) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465227) (lf 7896161328929044070458) (lf 5436465227) (lf 5436465227)) (node (lf 130857723248810) (lf 91268592222216) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 13758472325) (lf 918828887084204043) (lf 13758472325) (lf 13758472325)) (node (lf 106114751766673) (lf 123151745187880) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531272257522515988) (lf 8486529200181396406336) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023651) (lf 7969930269934786052116) (lf 2023651) (lf 2023651))) (node (node (lf 47830433718291) (lf 1008908580172857402) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115691405487) (lf 7527136367765052981292) (lf 106115691405487) (lf 106115691405487)) (node (lf 1558297154224209946) (lf 9150593986731289870426) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260681) (lf 8191291205416773091360) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 1117012563415990362) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 1116998268757737524) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401054597152) (lf 1103486373316771876) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342663) (lf 999907981276201030) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 136348502523915) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 1026937269984591896) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 8855419042361449857082) (lf 14966972615) (lf 14966972615)) (node (lf 62129856897103) (lf 81373255860236) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433759) (lf 102263909990452) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 963875879145439272) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 8265105227498765598796) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 7674638250666331865110) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945346057) (lf 918839882200645643) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581121) (lf 9371864818334892130348) (lf 1581121) (lf 1581121)) (node (lf 15101305051) (lf 9372026976508780085344) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 7674638258362913259556) (lf 3227927) (lf 3227927))) (node (node (lf 15100813457) (lf 1117019159478976523) (lf 15100813457) (lf 15100813457)) (node (lf 14564253893) (lf 1080980466318344244) (lf 14564253893) (lf 14564253893)) (node (lf 1876195) (lf 134703329247300) (lf 1876195) (lf 1876195)) (node (lf 3490133) (lf 118760544075846) (lf 3490133) (lf 3490133)))) (node (node (node (lf 581639) (lf 119855827861528) (lf 581639) (lf 581639)) (node (lf 1062946280693858444) (lf 1026943867054456856) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353743) (lf 7896125303430559924288) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735727) (lf 7674638245168773726220) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10805715085) (lf 123154362794036) (lf 10805715085) (lf 10805715085)) (node (lf 855785096216887446) (lf 1026938369496236072) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804653068439) (lf 9371927890719907987540) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775325369) (lf 6272613645666841002010) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120409073868947) (lf 1035933474257109003) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033746499) (lf 8486484153190006341676) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451415) (lf 1103489669972656136) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309863) (lf 114360215797796) (lf 3309863) (lf 3309863))) (node (node (lf 12013887651) (lf 918828887084204056) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 1026943867054456884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1099008066820260036) (lf 16443621486) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440993))) (node (node (node (lf 352267) (lf 102258474024967) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 918828887084204072) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 8412679173491640680512) (lf 5839151123) (lf 5839151123)) (node (lf 132507124990160) (lf 8191075026037589147668) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14161191059) (lf 139647037456436) (lf 14161191059) (lf 14161191059)) (node (lf 104466155389082) (lf 1008900880973856812) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426865689) (lf 9150566962934502342742) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204243271902) (lf 7453223284083444187168) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1302559) (lf 1144030862645379156) (lf 1302559) (lf 1302559)) (node (lf 11953868503918561476612) (lf 963872580610506804) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 140202699612319) (lf 134702523662358) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244351) (lf 130853024677926) (lf 3244351) (lf 3244351))) (node (node (lf 56627600613411) (lf 125351036878872) (lf 56627600613411) (lf 56627600613411)) (node (lf 1495239061920104516) (lf 7822284280641524072506) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 135805189808295) (lf 7969669054559328321544) (lf 135805189808295) (lf 135805189808295)) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p32870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f663c387d88f6b1e1c3da47d78fae1ffa3aac7fd0ea91c36414870c8f2320a43c84695902a1a52387c8110d290036387800c8e1b1c34006406f81a20164037507380ba41ca0c0c1812239448636190608f1f021c3c750158b4a40521f9c08907e5029604180a48bc31abc2f0420f80ca083a11ac08704693fb60438fec895f1ac4257413380c604ca2efc6af0bbd179e35785e68bc71abc2f145e58d5e179225ac6b1096912c635884b0895b1ac425644b38d6212ca371c6ad0dc51b9635686e4a23f1b0c81b41b18ea606c2846c147036501be846806ea23b01f407a814ea237172c01551198c6a1bba370c50d0d8a1b8288bc26501ae0d0c14a50798082018c83c43bb80ce0eea88ac58b0b1a444e244853ca22318b412d510f8ca61c123c1c7d70f052d462ac8b50a21b01ec066824300720232885c0f3026a048a884c027073d441e04281a121e544160f48feaa207065c062510180520e7a87fc1d103ed07d60e881f48e670edc27340a78e66029a800c041200143f6020806120f143ee0229000a1f314242d950f7808a406287ac041203143ce07790f1886a031203bc0e7003a005403b47578eae0242877c46b0b6543b63ca8718852f016414b507384d241ca3d1c8290f4543ae0438273018943a615180c48ac71bcc2b150e780ca09d406250e588ca0312809c0b1055d1ec60178090852f085414b901320e51cb620f805906be0ea2038c0a70e5a209c3d88452800b016400280708e6f1cdc05350e380b204ec0924ff58b2a3fd2855c13b2155438639680a6a1bf029c39688270e3201ca409c82b10261a5286ec059042600cc03750db80b201c218dc6f306351e063fe8780a1b31cfc3a4472f801a029c397870c8ecb1f5c3b250d780c606942688132a1a7062c03e90d28f27205c3c950d583a6096a3cfc7870f3d434e18b814f0f061f5c3a647578eae029a868c04b0496433e0e981f0a19b0d3c1764ff5814e11547fa872ca19709e433f50c981c20a9a846d08d0361431e1a482e8a18b28641838a02a1870c1c62850c1809e424a85fc0590192023403890bd8e3a1c9a111c2f3044542ee23e85550a3942e62aa8d34a16f067c13b833ca16b11e424e50b380fe088a858d0a3043242be3b08820a15b03ec0be50ab80b203440c181b102461cfc3a9506b80c2010c835501780c2010c80b472b8eca1f5c395476190161d82854c3b709d5429e23c84ff20bd4296811859aa1471ad436c50a190621f3641587cca13f166c81186da903b207c40e47358e6a029a84ec7c90fca20da3dcc82b0f71426e0e08354a1331af42ac86f8905b20bc416905a8e731ce4414871aa12f10dc06250958886162a849c1d103e11d8e4138762a1230c1c584508f834e03123adc8170eb542363a9871d902e1c72845c13b0361420e07685ab03891c964148724a0eb3f743f3479d8ba61a5483a87e68ebf07041ab47578e5a209c39147118082010c0bd470b8eae1d7c38587110e321e7484147318e62029a841d08300e51e6640b8798a11303dc8424771811a0a5439288290ee1421e04484310189421684280a68e7f205c39f50858e66404409147738e221dca841c00507511cf6413873ca0e3029c83887188e971ff43a55077a0ee1d5a840c28105c941fe41387568e8f20a43a34795904e1e52397c8290e5d41f606b81b1014e41c43a7507b815a0a9a83cc0dd00ed1d063a087fd0eb941de41387188ea306c4089875110521ce283ac82f102107ee06c81b083e707cc00a81fa82c302140b050738396080a0b0c10102c11dbe14a80a70ede41c6413872ca0df019414081d1041d202641a86770e271c4c404506d802e00a40f8506b81ca01da834c08502c13f8635a8fe0a0cf1ad4832c4ed0db5418e32c870083bb1ac41c6854d0959076e0ed81dd0d5540be2a8902ea0c31ab428986e0a0bf127c38ac7bf0db61c5441147178e2e20b282ec0990835416e35a86f8a0b3206c3bac82b0ee91c5e38b88190db5415e061858ca0ab1b1c35682eb0dc9414e35a86daa0a34034015504f8b3611dc3ef904d8f76127a825c59920931ee441587dca08f11f428e504586162c02821c479093d41062a186eea07f11a434147bb903e1eea81ec6c10e0140ee3db87cb905e1f2a81cc0eb054d40de35686e0a06b07042d947c1905e1f02819c35520630a9414e80c4a05f06f404c8178a05b1a647f7478f84fa08d2384c37f001a1e3c4138708a05718ac2a183eb082940a637a8675105a20bc40150278dae40962cc9023903a207c3ef50218d5e177c37684aca03f11dc24e501d83aa074c1805015887e405280dc32305f94066030901781ce01da274c36909d140562679004a0271d5c413876ea0231ff43a0500f816e02f4015500d83aa075c355500b8cfe1a1c13c900988860312803c0ff09253a6e7528e73097a3a6a802c19b0b0d400e2ab859ca00303947ffc06100ed1f5641387d49ffb152420d46e78a2a1b9a7fdc6390ddd3fe635686e69fef1ab436086e49feb209c3d8458984f219ba274c08908720fca271c4e90d42138a2c2c589018216127f9c6391fe31a6c7f7c5510ddd3fb60ec82349fd71b642e98fe990361fa641587e89fcf18e47f2c5490ddd3f8e22d846d01893f8636c8fdf8dee20647eec82f10593f6e35c84f90db53f66242848700553f5e2aa847d0a35) (ReplayFast.packedGroup 6 0xdec4b84d89a352417c8f289ab0a7e1bbc41ed19d125a14fc41e807900fa01ec476830b061e257c45991fd02ba362429c8d6506420c7c2b380970189480e1178300a0bf042c8d589c10d6a11d4241848912f2262c278905ea40316fc30e51fd862214fc0ae82fd23f71a7437751ed83820d4a8f2d1ed12f213ec08591e3021647948f6897909f647ec8268999010201ec2cc855323fa206c3d4840112e2471e2a191c6a3ff15148f351fda35627048f6897909f6414a8fdd04d133246ac4e084750912127c4c587b90ab247e28f6d1e5235627048f684830902474c4cc898b0f9a155c27a91f98fba16628f6d1e52356270435a854f11da21ac28086db10461f8c1838599125a154c2ab899923cf057429c51e5a3ca14044355021872640828f2d1e512f246ac4e086b5107a01e403e80810dae206c40c87cd1fba474c8f3851f0df226641888541022e04644768307125a057429e91ed05f9479e8f289790f9a474c8d589c10aa6155c4cc854123cd47de36986aaa3eb153c25651f3933247a62ab851ea3a701f404084750906474a8f2c445021613ec826899923ca1f743dc84a306ea47ca8f2c10b09f641344cc91e523d147be41186daa09b01f4040919b08f241343e751e5a3de47928f9d1f1205625c28f7c5450b2a06a427d91ab13821ad40ae8179009247bc36d51f186ea112c1bd89bb136e18bc8aa51ef821646ac4e086b5107a01e440d88190f723f7424f86f908ea0c4429e82fd01fa47b615e83f1005547a627d91e90b3547ae8d59053138147a68d589c10ab2262c2ab89990912154c2a291e78a7205748f2d19d1259478e3ee87df0f72207424f868b0db547860d7859ea3bf0dd42e851dd823212ca8edc5c30b8200aa8ecc4450b31475e27d849f093a042c1ba91d582fa106c0d484450b3d46ce2418536a35746cc4d5854b235543a614d90e8a3a714844cc51d18ca61bfa8e7c65f0cba03148e584710b61473632f80c4a39706fc0dc80c4a39318a437751c787d614da8e2c69b21c5470e1de84aca38301f4040853f0a8e46fe4cc919b12f146f61508354a37708bc30f51b985421a1a8dbc5bf0bc146ce8d991aba35246ac377869d11da0c1c187892d116646d611782faa35723b4183830b235546ce8d4807d010201ec2a785450aa246cc4bc899912e226ec8cd86530fa21eb420084450cfd46ce03e80810a9e15142a88979133225c48cd91ad23631eb43e851af85421a0a8d6c08100f646928d5c92d0646257a8d4c62d1166469e18788eca34b112c20051a3a17646863e7881d0db5467e21a84710189467618388eca33711e429051998106037c0625197802607c2817c551205e03140418178a32b150c29e5193809e07da8c8c7250f2d463e06a80c901a6397a8c6c3a9231743b403950f1833603b48785189806e016c065808d1002461e39e8722a30b1abc0fb51838b8a18728c0c7350f060c5a8bfc54b02f945f687690daa2f715dc24485368b4318e420c45298a5216842c5858722f31b2c380406f868606140375177891214fc2b28536a2eb033c01d83fd012144ee314913aa23700cc03945f98b9a446a2f9c5f30bf21aaa8b9c54d22e31ac4377516f810605ea8b6c54f0ddd45ae87e8174a2d3154405251678ade16b21b5c36d06d61aaa8b2c65d0dfd458e23c851aa2c309e438050dd838e437483bd07704053d5621f83ba9ea33d5421f8f50a2bf018c0d180c4a2bb1b2c2b78702a2b742f404751598c56188a8abc6670dfd45562df85dea2a7189c8a8c6530c41453e13c82a6a207018c881467d8cfa1bba8a6c6310ddd452e19e82b706014526319825ca28f0c8406250f384ee069c8795009834e40228a2c66f2287171431151418a0a12040ee513f86b60e9a89ec6550189165e2218596a0130a14804513b8b7e188a89cc5c50c0d44de31386228b2f1bf489941b38b2e06ca3a0c741041144d635686eea2670a14337501da03a07c2898c361077520ae3ad882a84ab0954377512f80e641ce83b9072a25b1c74039512b808a3ffa894c4330775449e36586fea24b18b412c512388d61a1a885c4630d0d438e31586eea1c300940fc50bf81c61044052482f82e61bba1b3c36706ca1aaa415c18d08461cc2414c6cb0ade1bfa413c0431ffd207e3f18598902f046c2a78178902b033401c82430ee1204609982e78da60b8216fc2df0d460b9a3b8c07b0ee11d5e03d8756852f098c14b470b80be1c2a111c07f0445158e2178562901701ec85f48018306442a3ffc18321c51ec603d87b08ffb013c0f846e78d5a1b9a039c05900e5053e03e814e84070174101409180f60242112c07f0449054603e81508757017c1d543a980be0ea2046c07b01190f8604083e0874f017c1d343ad80be0eb2103c05d040d082602e8208840b0174102412b80b604aa092c05b0249049e02d81268253016c094412380b6048a1efc08107bd023e03d808e8fef112c1ff43e381020f8a370c6ad0dc11fae40f87f68f8b207c3e24745903e1d123f2c81f0fd51ea641587a88ed320ac3b4400d902e003239dc8170e751e8641390e08f1b209c3d0478b8f1a1e2a3bdc78d0ef51db63c6876c8fc71f943f147d38fca1f4a3e4c7e50f911efe3f287be8f5f1f943d747f990161fe23d6c80b0f591fb640587ec8e1f20bc38747f3905e1fca3c3c7871001)) (q (ReplayFast.packedGroup 6 0x96a950c385072e00aa884c0132211450e0448087228549ee143867691371f944034895912a49ec44d529f9f0a398c11d8f8aa53b1edc94dc7c10989418e3649062a533079c2ec525b8a1a496a94bc089010a151429d48958612225294ac4610b65454631391508d2b1a54949c7bf09394a46041801f0022021408d817aa51f18bc377528d8aa2105a945c6230c4a189c33752898c761bda93bc53f24ed22561838894a50f020c0088087004207dc12e52858106021c12d82570c6e4982941c50f09594a063f68776a4ff020c04382a124c949f6376825aa4eb020c0429274a4f70c3c45f47338d9e1cca93cc5470a064792326c64d0fae1cd293bc089010a15a429d52758a9607040bc527389fa410a937c089010a1504937527188ee13cc24f48178106007c0088085102e05d2937c4830a7949b63768178a4d7004401081f0a4d3020c008808700421bbc933d18504b94996319825aa4c702d405482aea4c3004401081f6a2a302240439150a4bf15bc2d7525d8aae147292dc6c50dc9496605a80a90555495e329868283b309ec0ec820ea4ab09d49265253809a02920efc1df03c21aaa928c555249f1f343ee859aa49b0744107524b8b4a1632924c0ef08e5491e075834f054d10a604084290f41491613681930e61490e02480e104920292920c6bb0ded48fe075923d8332031291dc0eb2473066c062523784e6091c91ac1d3046948ce73180371d3120b64168818a46311e428e522f8bb23fa436c522780c6489a8f3c48923cd48b690d80c5010a0c02915c67724531c4c410517da2fa0e9a850d0a10a39489e03384e2a44b10848c583aca4470fe404750b3847642ca910c04f023542ce046872b2165487e0c480f7029d487613b82a6a437021c13e80c48e7318ac30f41158936436c39c81148827104c052863308e5041e0839068a433014c01552178b8e485636886aa844b09840e482390449484e17b878ea423094c158c0e101490aa615880af0551483e18e82b705f546ae2a880a302f90d5e8d58356a41b27042ac87b723e73f7437a4b1d971a0c3c58e51d597060c3c58a51aba1e616ca8d4c4ef209d3df62db85d2938311dc277849e897312e424f49bf8c7a3df24ddc5f10fe61f9a4bcc47712f11e762db879c936f13bc4d5c559213226662cd898b8fc620da4bcc4ef2132127c4b8c7bb1065257e2a386ee9167151c256486b8d8e1b8a291d1a90a451f462a591348a47148c4d5854b12bd148e43591d5133246ac4e0807d010247a43e787d10f761eb4459897908f226ec4b889b70a4626fc370903713161a7c27785df06ea12724b8d1d51332020403e91ab138247a43e887ad137622cc4bc807b12be154490489709377189c31589bb235a25c24afc523226a26fa459c523137e1ab42a788b291db1a942ef486ba3aa266429189bf2356270403e808109da47cc4af920d1356155c8f487d30f9a20dc3ee859b035221ac4bc85071316426418882eb06a521ae276904d11da21aa906c523137e47544cc84ed241947ce2768523137e47cc4d5920d8a2221ac4bc904d11db044447651f3a3562704276807d0102155c8f487cd0fba166c0d7886a83bb120c0ee51d58a4626fc2a286ad1165474e24184aca383189c37751bf81c611ca8d3c62f0d0d22ce8d388b322ef18b4377506581c602926c4c5570b3524b62a08483095d20f61f591768a47148c40d91ab21462702291c5230c4e1f3403e8081125a26ac8e086ef0d361ac441e91be925b148c3138d890f9a46ac4e0807d010247a44cc91a711661bbc03e807f11da0c1c496822f02ba36126c4c7cd2356270403e80811b11148e3e691ab138201f40408523238226ac6c4c54523e5148e4dd87cd0f5236240408523135641944bc91d309660dd43fb838d12e1419683289b70f5236248d589c10d6a13ec8d686d7234e25c441188b30c561f8c82f837523a9417e3dc87e90ba21a3c24e4523a0ca26dc3d48d89010201ec291897120be25e4904c37b0805417e3e691d30a1e12ba291d065136e1f343f48d892356270403e80810c56417c4bc91d3096612bc1ba85030ba2262c2da868f0a4626641f586230c3a14dc13f85670cdd148e2af8522a0bf1f3403e8081233626641f5920906ea417a904c0810f9a01f48cd899922ee262c278920788ee1ee424e51fd8c5247f28f8c48309654196314906510361f348f889ab238247f635786eea3e3419440d87cd0f523624903897923fa48244b8808100f647c42005209a3fa0dd4040906510361f3403e8d89240e25e48cd89990c5213ec41187e30a86469c45991d5814647528fec08120ca206c3e6807d1b12481c4bc919b133218a427d88191fba1ee48d589c1093a11d490491fd12e1482e2a180a302ba05ea8fec5430d6a16fc1f5853723fa1872904d06510361ea4040807b0805481e8d589c100fa02048e991e9133215041c984b2a3d71b4c27550678da60b8a832d1ab13821ad48329067135636248d589c10d6a1b6c27d84f512f2262c8cec393090212c2833cd8923d6419c8ce9205872612d2833d1ab20ce27028f5c547233b25e48ce91eaa3fb18ec2a986f4a3cb1204257519d89fe21aa82fc461205536268d48d89133247944d5810b00fa02042a588ed0616257c0e086ef0d621abc4bc89b7233611e482687cf09da1eec2d984a108c2) (ReplayFast.packedGroup 6 0xdec89088d2848b21f479b87670c7609123b4c07b00fe4eea3b3c07b00fe18b433b8893100a1da431493b8848b01f4040807b00fe4edc31686290c56224c47388cb03ce09143b587670eda20743f287cb101e1b5c94c85d30cf213b41ba837b0d1e112c29088d311c2236c9dec48311654eee316862911264ee647381e704894ede35986b512020ca43804f3d86521d3279bc87d010201fc313862d0c520aa444988e703e6079c79b86131e794ed60f38f7ca767009400981f6a7630fcc89d53af8d4e181a9d6c5bf0c5217829d5c67924521b729d4c6a905c9424e022909287570d6c1d5470b8472445a001c0030e154b5e22181a70dfa162a0e5c1cb25ad4e9e183830513e54e9636885bd0c014e8e07382aea74317649cfc89b0ced053e084814e8407071c1368202a73b120c29c539b819e10943ab53998b9200aa629cbed060e314a38bc6b50e2d4e5e21d85330b154e5631585cb07d218729c9c2a70c660aba9c8c0eb038a0a9c157938f8a964d6a9c6c22f04b126ee2db8f7d0c7a26ea9c5c275041d4e2627984f709f2339a960c6b70b6e4b0436c5387a70e25dc27a8974a70f13ec2788982a6a716dc9a986d8a70b2184033806309de13ec42d886f09c6154c7e051698156003c8b453838d361a5c27553818c6a1abc7f247178e2e1bd29bfc5190b0d4df63288604a6f707c42f253799f8221ba9bbc215111d4dd63f18788a6e71a849b8c6a905d14dbe0c884c1024947be2a184168f931ae426187c923dd4db603f81cb0e19023e065808ea6d71b4c174514d8a9245329b4c06700ca1b3c3034091848602429b3c1c704054d9631e85eea6c7019c03186a50d3e13aa9b0c6b90db54d7e2608982a1bb084c86e535d905a428a9adc6330ddd4d663609036a6af006c00786b102354d560ae92e8a5f71b3497d52f9860e24ca0e7c313123e1b4c97c41cd839e073438753538e1e20629a8c5bd0bc1388e352869f09cd18267118e1e8c0b182434f8604a69f02e405581c4a5e71b3c979534d8d6a1bd29a5c3eb0c394d2631c80a308354c3e364930ea68f429436e53458626416a1efc35f07bd4d0e2a086eea68304d42cd533f904606a499ec7e30b354cee05c80ab038a39e28c6d30110a5002e289811a8007002c001918ca67315448a653378c5e177a73cc06300c239e299ad191011d1cbe035872ea6671b1c17586e2a66307dc997c6370ddd4cb608884a2a657019c03083d8a5ef1b149914ff9861623427e0cfc11ff24bdc81b5325817a02e403380630b1a4c942c5532380ce018c24084e69ff302f405c86c526453f0697b8fd11f823fe2994c79106fd3fe60318eda9f833fe425e80671f813806033806300c238d470084bd1c553fe67fc82eb00c64bdc03384e312924c9e18588d49ff34bdc7fc53258912139a991c6c10b194c86713813d1bf539e66fe8e791bd6018c030931f826a37ea73cc0631bfa01847054dfd9bfa04ec0a08e6c9bfb39e409b8eaa9bdf37f409a8dee9c23006c007811a9be7018c0308e011be63842989c2eb038937ce09a8df2a5ef21ac97b80b9017a14342c693130a26018405580630036003c98f8e0105d607147588141023639ca98fd2f7017202f4286858d2626144c98f82eb017202f42c680ab00c2006c00781c51c2204d408d8df2a63f02e4055801b001e04dc09d82eb038a046c73f531d9ef64c6e7e085ed1fa94c664b4830b11fd47ce8f987daa62f019c7cf5313a62621aa98ac6f9103f207c41b5313a6020bac4294e238422388a988c54502ba05da737c13b028239ba987c06700ca1964304530391060c2c43d52f7a5ee144c36082eb26054c36423884d860e2132457c3071219222e445889103ca07a445753038036003c08d80b90156071497d93031d024c2c18292fea617243445d811110994c262a286eea6074c0c983c91f260b0c1c46f5303a5fe06bc980c30b108d4bfe46192fd860e240a97dc06500c60ccc97cc2b705d14bde36086e29e7708541098f3aa5eb084c71952f380ce0194978c5bd0c0d4bbe007801d03ed4bb6032806306520b7a820c63920811c7e08889c0800b1c7c3cd8005074d4bae30c861b0c011c2e3858204a5d30adc17e51f58a8a05f2896d1f502351e96228912d0f651e4e20f83f707be0dfc3c987a4a5cf171431252e59e22085478652e3818202c40e252e18cc642ce2e286008ecb0d8c1f9474d8d9a1c020a7c53120d1001e179823b0e9a053c000800721651d363a6874b0eca1ca41118003011942ce13090b2a5bf062407b812aa5bb0d2c17d52db86e21aaa96cc0ab01520d8c028802aa5af09a410452d580a20e7c25583d8a5a7063c09552d18a860f948bd52cf86162e22966c5090b5a489c7f152cb82f245fc964c0fb20d1470e2b785030b5a12048e184e0a58f472c95a52c58cc21c02472c13305d1222e962888b03ca2392962c1eb03ce21ea961c065041e008406252c190361fa42e852bf8cb24af636486fea5771adc36b52b9890247da894c3d722520f6a95bc691058d4ad62a585b0a5671b341948702a0b34acc3f685d30d121a4436c9059058d4ace3bb8821058e1a3436c52b18332486a957c1e9058e1ddc3bc87ed0f7e174c347849e89331a3c24c85d6a55b1bb40bc817700920292955c3eb08314aa62de85dea54f1b4c27052a58aae146a951c6390146))) (q (q (ReplayFast.packedGroup 6 0x537e0f58a84a9bb0adc95c54db8416182a681c55f1a05536635382faa9af079c55454d58c5e4aa2a69c6cf0d5553460f28ae8a99f0adc19782faa99b150424194cb80a6013c25954c9a7f6416a1b8c62f06e1531e35682b70d8e1aaaa62c47d1681530e0f5949ca35f18cc8d75025a04a414a181c2b7060553061868af8a5274a4c3f754bf83d607a453e505d8aa24172a23d4470dad52f61858b1ea977429c4f354b986162c92a5bcb9b061a2c0aa5ac111093d520637a94810b312cbe1858b2ea95752ac5cb54b386f6417aa58c30f16b92cbe1878b2ea95f0c2c1878b24a95b0c3458354ab861a2bfaa54cb95294f0c3457e54a5a94a2cc6185830f16615296584830d1741528e1858a26a9430c2c644549f8d2e1a64300549d83ca2b5aa34d4690fdd526e0f48a90a9330c345c754978ab21bd23f9c7f3103152562db86b71fd5524e27d8be0a923079c54c50cba1961a1aa47c2b70da20b92953c489254d523629a86aaa9170c2c5f65489861e2ca2233c4670b61521e36783b709c15216231867ea9071b0437f5481888a18ec33f547f8a2a40daa3ec6b70db151ee222863b0d054b6e1b792daa8f313c427d8d0286e300a400b8370a8ef03bc153547588d619faa39c30b28e30c3c590546f856e0c7417e537b88ea127a1b8c37106c64deaa36c48923d551ae2e88fe920a551a63df84a2a8cf1ae464353e588624f92a32d2a10bbd518e0f48f7ca8c30ccca2fc6cd0e05413e2ac904ea8bb34cc2778d0ca8b70dec80f54598d9e1802a2bc3d1008e0f62a2ac54502ba4f4c29c4987930e1c0aa29c14d0a3d514615b944f86620beaa26c6b50d763512a25d44b11a550bea178900a8970c1c48754498d961aaaa23c81b0f9a3f5aa22c6cf0c1533e62ac8cf8a3bb15341cc91dca887058c2d75441860e3082a1fc307181550f60e092caa3f31f348fc543b860a2e02a1cc0a3286f13ec8eb86dca86b2e0c1828b96a8670c1c615543186160c1c602542f861650b2606c307181950b61838c0ea8570c2ca14c3071805509e1838c42a84b2e04a11c305172950861858a30a83f0c2c6454c8f8616323a853c111214d50761858c7899270c2c649541b86163242a0cc2ed1b39505e01380170235475e2a8881b10461ee43f191d6a82b43a43415413888a19d2a08c7bf0fdd503e364860aa81b0dc4a05c3630bbd468635a84fb23424fc2a04d3f9278f4f1c41954078d4a1a7c2705405871e4aa2a01c37525515006349849ea7ff206c36c53fd90361b729fdc311029a0bf29fcc6bb0c7a1bd29fbcf7d0cee08442f853f581de0aba9f9c6c30c014fc623c92a4a7df123435553eda0be206a9f5c0db00e14fa600b81f6a7cf06541aa53e5887a1a0a9f1c4fb09454f860f49058a7bf3df462353dd853e097a9edd3db060e0c2c5ff53db96fa0c145c853d9817e0712811c59f20461b725c6c305171920b641686daa7af15642cd53d58ab2412c4e053d38d361bba9e8c7bf1046414a9e7c0bb00554f3623085150b594f2e029841aa79307bc2f253c7903a428a9e2c63d24814f0e0ca80c4a78309cc15753bf90361b5a9dec6c10e054eee27a8a3aa7730e4420d53b789f613bc5e7539789f613f450247a581aa1e92965c54b2595001e13280068ee303343b852678dd2499a9b2c6bb26c9001606a80048f270d743c9524580ba4912846c0d12119483635e920ca44b03549124529834214a214bc0d3052d4e3635382fca6db18b49c64091807202429a4c05d26d94aae2a192aaa5731ac495c441381c6104a91fc277247d492e0cd924aa5ef00dc046510b8c62442a111c26b0445158e0c98562901700bc40552838a8e4a0a458c54511613cde2a08f36a55b06849cb408f806e023a900c5512691479e0cb8132a3871b2c8e151b78a8a479a7f6c62f236d200602d88008f6303243d84e458c5248020a7c1a1029d26e628392f6916b09ec7f64715848a1c54313862d1169000e2f6800291c31a3c29048b182ba14ea3f2c5390d520c023f0c44304fe03123d6c44b0b311c5638a82450c5a26e42a986ed00fa0204183830f113239143d387ad0f961f8428f88a702ba1f9445084830a7a184c90747e5916223841fa87e5255a4edc225859909fa210a956c6ed038216cc0bc80e325593916458862d11c2020403d84031c8a0dec4504e45810201ec4708401088a100c1ba91ad276e1bb403e807f0a1e16cc25a816f02c639143098e428e2b091438a89b8a73b0c2c1838904937318b43d5c30b061e227238ac24511c21c549db91ad0f561e9c40e87cb137218b49dd93b906461c0c187939ca7771bb40ae85390a761aa43098300a7730c3c03e8081117247a445349b98c5a0c1c1878898930f1a8c17d4715848a1bb438a8867838216ba38ac50f27721f9431484ed0a2a14244dc8867130e1ae438a880e916318b431488b08fcb13b4470808100f60dec20187ab0fca1eec251849d058a12629dcc62d061e22829dbc62d061e22aa9cec6b30d821b6445b52b583824ad279bc15d273923c637182cf0c0522d618788b491c30c3c316862b113d21f615b82e0901f0444938476d83d2174a122c62711e209143168893051a21f23b5c50509591da628793bc848b091431388f08ecf12b43509036848b21f412288f90c5a18a431587691126239c465876b03ce1f947be85d90a46) (ReplayFast.packedGroup 6 0x4b5e96b858b0b0a06949b55433a8662f02b11d623185958ae051928cac531aa4170562793f6157c4fc4a559462044463c4a49949229542af8a4a9ed329742aa8a529c433da479d8e20ac4b014408d4c0d981a0c2c1828b8a981b30345cf5623860e2f0a64dc54502ae14f2648cc910aae326aa16d42d1741588607e80ff0d55587e3169134ac3b0aec170561b83361632b0cc19b02ed585e2a885a0ac2b0bb417056138a8a14dab08c1c502e9583e2df86af0c5a188c21e85df06c657cc98483f2ac1b0c1c440560b860e24aab04c91f0ab22442b03c8bb060a230ab02c3051711580e1838c14ac030c4c9e255ff80c602e419e82deabfb025c0bc52cba396031404b92caabf7124429c553b85da54eaaa2c6d921465512a05c30718b12aae1838aaa958f0c2c56347e58b7e18b4117861f2bea502c0ae85450fca0bfc14286fd034e452aa05c5bf0c5a08bc30f8623087a53cca0583f2abf31abc8bb55f78d5e57ba9e3d3c726995086a108a06abeb08bc90755f38c5a3fba8a3c6af26110c7e18f9146abe3055417f55ef8c5a57ae2a586eeabd3025c14f825aab1f57a463b4a23abd613c4af584ff144510fe21f83d8964b563c59255ed89f2290aaf5cc6b09f22882689ccf514e613cc68955e9990a13cc51755e7abce13c427f89e2abcf2d0427c89e0abcb0b0c25055e38a960704aee545787b2515c7ff552d82ba14f25bacb7503d62fca596d52d165957863688602abbf11e423b8c7aa52b142494a55dd8a1243baaedc565236d43e60e0854b21f15246a488af8abb31b1ca3f55d78d7a427437a55d58d8651faae9c30f1519574628a9294ab9f02c42c755cd866e055417e47058ae61c128e7c54b239e1bfaa62c4792989545e19a951705f54d069a08fda99af13d466b55cb8d9e1aac9ccc5c7273157262788d08ab8f057417e55c58abe5322ae1c4f914cd427684e84c494fb0c2c1878a7cab83468c5ac55bf88f2532640d88190f9a3f74a64851ca683206c40c88230f721f043f19340ab7b468c5e855bb8f725202416c6b510594a6e94d8818ab73506c5ed51a389ea468a8f2c50523c92a46554830f152156de0458402a90b18c4a4255b5876e0f42ad9c659257e1a04879867eab63154c31d8706ab5f2da41878be4ab5b0c3c5dc55ab89fe13c452555a9aa1a0312a78c47d29e21472ad3cb67061e2f7aad2c3b70c09428635e847d0abe428437c54aba77a564c2c34b27964e52aaa4dc1eb2935537e0f494deab4705340bb54b1a9622f52ad0cb73061e2fba4ccc9990df1438602790e0a9af526c18794d6a937526c584559f89de516aa77c55129dd542ea858bd8ab3b1a2c28e559b852219daaccc76d13ad54b6185952c965b2cb45ce5597861e2e528f9d1f30b3533f62ab855919f92d462ab8b509493155c2ac8a48a07740ec939559583ce272a596c30f1659564e81e8443277953c6a7884c4ab2310ec2c350e588ae4392a44c0290925411682294891731563e1858afca95f52bca54558da8e22e42822c30d2089562e34390f707a956261bd90b528221762ac3cb5d061a322aac2c375266d560e0bb81792b03012408d557f80a607c294ec477253955f6058858c9fbf3f7c36d51a38d72468a478c5bd11e155e6061827f2af155ee14893aaaaf345e42c38704aaef1b24380557581da0714ab9c0c108e54d069389341098952063ee883129012b06147828d158155c61468676aadf122c355556d88960a349d5556b87ba466aab4c015004a046a3e7c7cf0f7642d2a40c6bd0ab25202ab3c55927f155963f1880caac701340bd5561859e0beaaafd50124524aeaaaec8210ff217c2aadc4450aa61662aa8c5bd2aa1556631d86fea9f70534a7d5557822249caaa6c6cf2a99555627e89ecaaa70edc1ec45e38b7a178aaa8c3b728b1553e31785e6aa9b0edc303554b82aa059c81952158d5e16f490a54ad88f249721c4c3890bc92cbe59794aca8e751ccaa1554999d214045235547851a541215ec2bd05f5551635b8bf4aa872be41868b9087cb10d41f28414aa8310ec2c64019810a0064a91553faa360beaa9ec0ed20b954ee09982dea3f342ec2aa91f8aa7310ec21e9482a933526457b553795f60c345c95535aa6a2f742aa8bd0aa6b15642ab8bc4aa672a54a98c30d14f154bea9589fd09f22f1aa96cb05061a2e72a95c50109ea27e2a94c0df05fa549e0cc8176aa4b09cc07082aaaa470bf417f80872a355486042808705fd40162219004aa3f02a405981c5102d54760588586aa370af415f802aa2df02148b75519818602c415540df82ee05ec06f81c4aa2f09fc380551588861c02a89c0c30b0d544617d86170d554a3e357928e8ed712042a7876a8ecf144c3b3508980b64222a87c4810ed554360de8354aa170c3c5b055098c7a40a2472c31d056e2392a83c55f2699541691590a2aa07120428384acaa0318f433a54058c6a5012a7fc55909ea1c5aa7ed00d03e12c9e187830b164d14860a68520a9f706a40bb54f9856e0ccc17e54f7856e0ccc17d54f58ab21662827c4ef209d53ce35786351fdd53c63e287cea9df18c489a4cf98aae33e2a76c1eb03d22a1aa75c2750d0152b6a568b9ea9d31b442e486aaa9cf07ac0f48a8ea9cb157c2ab8d06a9b71a9435094da873315341cc54e3861a2c221ccc09f0732106aa70c30f1655)) (q (ReplayFast.packedGroup 6 0x26d24dfc477098526d60e786d311aa02f405c806700ca018c030858d11fe15644da8ecb1c563dcc423931702763c6443d834f042a3e3a4dac1cf0da6235447f8559040213d44da905310461f8c0e788d511fe15640328063017a02e42c68ebb00c2387442389bd8276166a4dac88f0da223aa4c0c63b0e2d223e2f6871684031b4c0e7820111ee23547e086c1107f156447f42018d9a1b4c10086c7039e26bc05e80b90b1a263cb3e897b0036003c437811b0a2e0444752472f839e563c2ac855713010e9643a855910b5080636382010d2e0e8e313916c84031b4c10089c3039e02f405d80b900ca1b4436689bd0b1a27144d7866f137d08064e186d3111e26d44c7883f039e02f405d80b900ce018402b86d10d9a26f4437858d138a26bc337863d03fe080408f81211f8638ec1d183a500da1cba4dac1cf017a02e403186cd0b1a26bc76d49b187264cda4d7c9c50ab2263a4d4c4fb213d269e2ab95be925f4704497499383c63df24bbc6cb00ce018c24489769307141499149778af213aa4aad2290db1237e09b81351c25221e032806310c31a9c34f82e4839f221c05c80ab0036003c0e789b11f821b844c193330d8e237c8308861038a25dc08d81111d0225540338061098204ec6f6495580c639d248fc1e31fd522a615b91b4839f3e444d486b727fe26bc3f48f911352247c0328063136a3f1489c89a7276a22a44c98553278e4d7431d8311240e073c4aa52078c660a8434049939f2226a435b92270a0a25dc031806710c247ac2448993214e237a89ccfc50f72247c03380630b7e4cdc1ba839312ee44e44da80bd0172154c2c593c70c763914293928ea273489c276849d08ea47aa7e2c7b9123e44e44d385bf1f8944e67c889a90b6e1adcb564fc593064cdc1ba839312ee4e1c80f4f919f22247a7cbd053240e206a7c8c06700ca4df276ec06700ca018c36896850d4e0ba248fcedd0da2247a76ec91f00ce019489c491f923e02f405d866f135f4bec983491f935e247c4d88fc10aa6520c4da8f97135218f403380630dc23b749af8fc48fd716dc4188833106a1fa43f5871327ed247e7c889af1f2e26a448f8f3d1369247e35b86d910323f7431e93c50622551c98288a9123e5abe8dd822f29b146ee31691ba9f233e447cbc06500ce18127c8c9a9135e02ac05d82af12aa0a4403380651f2e3e442f68f6aad5b441446f56ab8c5e5a9e1c992a8acfb12dc9c3897b09de26c2b30c5fd2c694f362a493cc93771aec4dd4529886a14a2002c1350009585e36296a6abf7189cb3e55d18146585aab7c5492ba154b62a2952c8123033404852ab8c564aaa97bc0cb25ed479e2a295faa3a718dcab751c38a82474a8bec0f923cd42162a391c291e3016c84247ff8d8623c2002c1832cc1000609d800520221ffc004800122f95aa614f829901893a5629f8e94ad4f142c81b56a58fd21762b51c6c90cda1c02b50d2bf0cb2418c8798680ad3f18ec33a569d81da425a8e6c1c32d31197632e91ccad375a64380870306a60d4491dc27924755a66196832b01895a5e195870104f2426ab4ac1c306a93a562b485b09c4f3a5471381371d854f7604b93dcad2701340288174ad23020c0448418ad1f0214044853cac8b04bc1725611ac6e59128a5c085010602a405996108033021404380b3016a452c00c568d81ba0292003c0cd000d584e2a29612a79f02d49e74df9828204d46fc568b8d4e1a7c17156898bf61aaa8bfc1c122fd5a1e0d3833cac27584c29e917b03420312b42c6d10c0d55be2e181ed0bc14f6605793d8a9cb06548344d1f82fa05e407d922099ff539467f8d1eaa4700ac0ac9522a63f1b4cab747cf8f9e4fc216bc2d70d552bce1828af29bfb37f4705931f1bd55a0e0d08174ad030c1c60e567f87161214259567d8ca2187a9f7c6cf27dd59ee0cc9649038959e60428087060159de31785e0ac770224b1d5675834e0bf2b39d63723ed444e889853b2ce310d42c6566f815202d415355fb82b657ea8fbc48923ed445688a853aaccb030cb32566d84e609e430f566b84e608d2b34c19d0265590e2df85e12c86599e02985dea0f702fc83d566581620a9ab31c19f20d1465e0129196ac770d8c015509186122bf273ec30f2c7539c618490909bff0c1c6204df19bfe39f46f8813b1ce1598607981249d5f0a8412f4e0f89f628326ffce0f1bfe05047574e0f826a04dc707565f86122bfa1b7c36f07e550b6a16830b1719583e2df960eab9f02b4ae7565d8502083ab2dc30b170559661f88e449023204416f565782ae14e279dc6d12c6e1aaa794cc4b0ab230e270dc03121b5385670d8e151e763ca2b2acb912ca70c1c5ff56519772593e1838c22ac9b0b94b25c1050d55592605780ad067954ee369953aac8f08dca5256458da64fbab21c5bf0c46433c2f05637857258dab20c065017657fa85fc04d217d58fe16686aaac7b135426686aaac770c1c58a563981e642aa710c4892c25386e70d8e20ac1f583c30f4fb59fa63ed43798fd0ac6f0aec01556358506083a7efc6b51fbd58ce345849cac33586406f4cff8ab233fa70dc2170422386aac7c9b5134a15544c84a239446563ab18d60706164bf2b17ce291f1608547b6448d8da6123415d86aaac5b153c7ec802b022e12ba555caab060a0c2c5494aab95562a529b5c553278d) (q (ReplayFast.packedGroup 6 0x80427681cf26c220647ee86d50172019c032806300360bb44728ded0ab2426438b83110c760ba4353860b2c1517ae1c98637255112fe08f81230016073410081cf0daa02f405c858d00ca006c17688e51bda13b49b088191fba1ae4033806500c6156484c8717062218ec17482b32636019c03280631ee63aec2f584bf0e1d08062768201039e02e4032801b0e5e23946f6472fa6c220647ee806500c642641d2c31105bd080605d806500c60e94aff41cd8016048c27688d5039a042c41d8991039e02f405c858d20a60c1c40d8819104624443dc8fdd0fc60c3c45182010e5e1c5c2cc863b088a46bc4c693f913121b962e291ba8403244479b8f8f26f625d20e6c123001623544c880bd017216340e681cf09da216c497933f20a5073636a80bd01721634397851709060802005c123039a263c372801b001e002a372c1cd10b607344c788d502461b94088851312e91b960e6898f1f821cbc46a80bd0172163408f81cf017202ac37282eb129207140d78e808dcb019403182e50d5208020e6c1cf039a23dc47f85591f81073637281cd024602f405c858d023e073c3a089af111e24bc032806310da0d2c42f82e8925f018c6f9892f1cfe04ec739492f826e0504758488f839e02e40558063038a25946f981af1cfe04dc75847418172073c0558fc10ab21d040e28969035e3a04289811112fd1d060e78fc10ab20bac3a046e58246073c00d800f02361b9428989ae8dcb047c7e088f725f202e4032801b11ca1b92436c8f700ca018c172885f856e4be23a0c06500c60b9415b8dec8dcb0c2c4b243a5856e0b920e6c3a5039d048e05e80b90b1a047c0e7806300c2217c09181cd0dca1d041d2c86f074a3f023a0c4f71c4d1b96372898e839b018c03081cd10b6140471341cd80c6018427a8e27074a3e9a091c85f017a02e42c681cf00ce0194031886d125e1ad44cb905310323f744d28559213238047de8f791dae3a6c13684bf111e03cc0c78137024607343a049a5925e21b44cb905310361ee442f80bd0172163446a89a50e5e24b44ba885b02220c1c24f84751f1d2696033806500c601847de8f791dae38d47528717105a223c21683ad01e6063c09b879b202204924cbce1d125f073c436892f132e156427b9378932f24bc0e7885f131e3f04397892d12ea13f49c2492f90da217c05e80b90b1a018c030892f131e216c6f880b901564c4a497c1cf00ce018c2ac8fc11c023b5c74d813710dd21b642f88ff1322073c05c80ab00c6018443a84f71be206a40e282eb138a4d8440d88230f721f8c38f897f125a1cbc2cd485f817a02e42c6885f11fe2644708886d10ea24bc4e28fc10e5e3cdc6f6492f932202f405c858d039e018c18393611272208c79b87e30e5e38044de8ed690db073c27b887490bf006c007811b023e073c497872f1f82217c46a898f00ca018c436831105d20adc715486d9c7620b242fc92f0e5e02f405c858d10be02f405c858d1c023f040e780ab00ca018c436886f09ee3de476b813b1e4607141a793771f2921b603380631d8a3e9c25e8f9e90bf073c27a80651ef2018c76b8e01132e04ec068818310be13d435e882d04da21b24cbc1cf09ea1af484f492f839e02f405c858d0906150429c89a51f82265c700892f11ee13d40318ed702c6270c423492f9c023f0424185410a72073c03189b5125e058c76b886f138704ec79149b59c0213d424185410a72018c76b91ff02c63c8c09d884c932f120c4cb49a5890602f405c858d039e15644cbc8d504030c1c7c7411f839e047c10089970daa3f0436086c512060e9427b9326932f073c10089970a02047c42981cf0402265c2809300932f08044cb892f839e13dc4374201823e0804481892f1f82266e18588f6925f080449786c7132f1b4c4c7492f8d8e08040e784b70d9a26ba481c1cf12ca3f0436086c512d220fe2ac89488403047c41f82010da62522100c11f107e08042a981cf0d4215544a788c3060e47fc481483f861608040e786d30d9a20fc46a486d8db6208c3f188190f82206c3e6847d23463f5c2cc84c500fa107c844447f81e611fc26242018daa047c05c80650036080441683112a7520ee18589488403047c3669318823f073c3698201136a1b34497811f132226948d1814d28de37b208fcf191d9624bc36989c3136a073c100833f0d66015c08f883b10b61b6c4168717104609c43f1859b0b3206ac0d68425014e1e04434c307062d047e43486d1105a1c5c138833f0d661a5c08f89970c7a153c8e0899a823f3f6c40c87c108fa468c262811f060e434a434c85f0da221a4359869f0db61c5c40d863b0c7a1f344368fd70c4e3e461ee861c9e333c64765c6d30402387676581ce925f073c10086d31d9602f436980b90d9a16344da86a11c3a02f436980b90d9a16343508f1904021acc36886db10323f748ff854113861a5c7c8892b27f224ba7c8c30713693c6605e86d301721b342c689c3039e080478c86d10daa019c032806300c2006c007811b0a2e3de476b8e351f7a3a9409b888f10d13e3e8ff89109e331acc4c8897f08ee4d0443a49c38d9a270a4c2d2c113093b2e27a8e3b8a02216a715c3071221270e4da86d31c76264471589c29c77073c2ac89b51bda38ae369872f0aa61a848ff4e1da3fe37b6183893893870c1cb0449b58d9a) (ReplayFast.packedGroup 6 0x428c9ae881b29921f344f8885b85e21472161d59d09da1a5c34e86b10d36219416189d112ea28ec0f4830f292a278418583071482288450683b709ce13840d2855310b6291c2c0951706462796b5495a890b71a649e3863b23750b0e43282c3092e126cace8a4b14a60c1c507885b28c10b0e27d8497093621945268a5514ce27941618a6094ab125c24d8a4a949b13b424d93ff0aca154cace958f22ce125c08586b114ae297452681c106162952526c6eb252a16cc0be91bf149a28e252bc49b092e292c4324a4d888a022c0a6840523621472432d59d09da042c37586af0d3a1ac45268865147e126c24b84fb14be459c53690a310361f349ff85530aca4d7452b94c90a3a28540a6831302ee070451453ff8dd61a5c34d84e12cfa16b2525c6b5058a4ffa42dc6970d3a545c70c84fb09da1bac525885b0ae6581ab05c7cb0d5a46fc988814d14b61474a56855328c229da2b6c6e90c761a64356886f22ce29dc30f86eb088a19cc2d685b30ae215b40df81c1239643ac90d8a2f046236cc1898a1aac131ab43758675088a16cc0e0830b145d25d6358958f12e9497eb049611037e582a8b3c6eb22ba20a48b3925f050a5844b4e53538d2e1a6c2bd813109c90b0e2db86b70db24d4c40d82c30fd21752b05c6eb2c160312102c1c704c60812206c40d073d59f61de8dcaa66b033c44783f9266959d62b885aeacd31bac2b6845f0b59432e2c0916488675844ac786970d3610cc062500b8dd219fc865958f0d2e1a6c80580c508821382b18c0c10dd210d480556298d5a13f40888be4ac231a5c34d819b032e1392b05c56d25995826ac786eb0b5e16cc2b88fe2ac0f472c7f185b299c7338c2808a40abff28140f58a6aabf713ec27f8a6094c713ec27f8a62ab3b042c375916eab1f1a5c34d806300ce139aa9dc46f0d0d523634b8699076e180434d84e10886139c0d286e90cb65234a9d55558cb65a72a9dc06302161bac8b780c4a91b11bc34380e707b151162db86b722093da6375869b016e5a3c2c34a4994923da453353f7876e51129f2c62d27a3171430f5387a56644d479e53278c4e194c33f93270d014df604b825ea6bf0f748c1516d8d6245b24f2c9fd0cc217149be861f061e2794117935ea70b417c9df537d8d921984316870113ca4df41848a12a6fb0c8c1868a26a6f3198479e47ff8ffe40f29bbc9fd26bf0c1c5095343ac2200aa91dc6590c5e5a8433f5135888648ea458c3eb11613dae36585830e053cce221843b230538660d096748c133ccc3048e189e673ccc10a82131e813cce79982171ed53b6e89a82ec831b06240c68eda902b0d0c1328814a68307448c9533f8d624d0a993d48321e640f2991c55726994c8635c8555204d427623b86bd21321564277909c937b153c4de404180825a3298dd2790a8e140c256c05109594c5ea468300a6271714afd530d8c6a179a983c54f09654c1631e86bb20514bf63289182a453021c13f969ca37f1bac0bb51878d4258a2001c42d0005001625e8004a2e3032403942218442053417982ff185544e62ab8fdd0f96567437a50dfad321c0a869c511206d427e5778aa703d62a3a847c1e503ce2fb24aac9550cf14236990814702763b0a16ac20f05aa076a83ac02f0119049607b81249f8b40348c94fc38a8e45c20a8c0f702a1077e0ef82349f7b10ec3b24fa783be1e3a7cfc35f084e0ea27cbc02f21b53e565828307163137e6875920e907720ec6fc8de89f1f01fc03e8e429ef301140fb81f11ee718dc2ef4f238c5a1f4278cc9fd13f215645034ed781ca065c0e241b381b206ca765c0af1ffd3b1608096689d77010c08d4eb181ca0712752c43906d20eea404c63d278a0a444044e9b84f2404c2c44e7f885e10942cc47418c521d02327c42f0c9d39ce31982589cd70fac8ca4e3b8a7e15a429c4e358c82156c37a49df8222277a715c47709e24f4424f4e1d8a8a44d2700c43b07e537ce6f989e509f627825b4cb4d2aaa2da26f9c50109fe2d126f6c62b2269226e33a889b0ba1271636889c38b8a180a4decfd9095926d69f286550c3926be234908e934b1fe441a499787e214da4c8d3c520ea3df24c6c5fd07ad24ce06d84230edd249e231863121d24a8c90080a30722097c0e9802a881310248df491189e23e5a486c5ed1f410b163f487b90bb20b1425048bb85fa1a74451c62b1fdd10ce878843309c1225e02c90de90f3021c041825710f1223e213835f074d078611a81e10c3921b62c9818721190456018811490bf023c8c388009077050409d8e6a8e8316fc30f472f8ca61a0225fc6530c3d048e09188d500164bec71542b381a601ca091c00b0246073697d96308247048c2a980b9017a161c0058fc1023e019403192fb06520ba434e81cd1176151415941cd839e4bec986811f00ca018c19482e90d520c1c4998fdb10361ee42a2871f039a2432159c6ef061218b444841cd8d62019403192fb065224cc17488811fb60acc40d87e90eea1bbc0e684b302160b1c18781e9112e18dc49341cd86ea0e4c49381e90bb1048e00592b30016048c0e68201a5f64bf20e6c00b0616048e97d96068017047c0e7806700ca018c09184ed00161b540e6936110323f7410088ff0ab2426438b83110c76145c358854f05d21a9c30588eb27f247044774201897e047c091800b039a))))) (q (q (q (ReplayFast.packedGroup 6 0x341e79c8e611ca208e472e4a65a71229946834d1588c23ff2532d38909fa336a528c5551a29291668e8cfd1a5528f651e8a65148a13bc52853bb83425642713c1a120d137ee15b81069bd7389c6f58e6d028a37ea6f5c13f027237aa51ed3bb2b5628f29ddc4fb27755b6e4fa830714154236b1a861e913716dc44d4e0ba11a382aae2c47d2b895b6655981e917055b5e1ee863b1c895b56314823325424552b69c4f128b549ee31693e504b218ec93d56d18d2e1bba488c37512215b3e31485deaa830c245c14e19a3fe54b470c9540ad9b069c2c656cb8c5a08bc31156c987d64562b15c6392c5548f6142923c9f0703840258fef01493ce679c8f83047e3d0279cc24304763ce2b63c66f087a188ab1fc62b2305422e0c1908a8ec7143417642258066085c03987190ec608920edc1db041d011e0238ffe89ab1b4430044cd8266133426a963ead8b18b412f509781de425ab61c7530e3a5aea2ffc5f70bfe1aaab44c5f52d115b0637f869f0c393fd60c38ff4a9d30ae4a6d94e8ad7f09e432e80c5055e110c95956bd842a0aca16bc2bb020a0b5a84bc279212d5aee068814721b5581e09e9606ad6f10acb5b56b98e861e7c1d656b789820eb2b5ac4410775440e0759102ad67019416d86ab06ce04147ec8492883f107c1ae83e0ac970d7c1d44a4b8506292a9f5c67327d5040e081964a9feb108c7fa56b180c2039c062426b80fe09ac398521986ce4862b56c1a502655a860cc9390a43f041479d50d9a5be436490f4f1389fe14046704eab96160c241868b789c173c4c705813f1d5539a609f8145028e39a2b4ec57b2cad422e068908a96d337cc5b4568d8aa2106a833d63720cd595e2a2965696170c2c1878307161559d62a88414acd34e9c504ca09061627c2b14c6510cfd58262209608ac171abc87f5609acc217f401483baac0f060c25e8128ab531a5c34e82e491e303cc47851658ae64592562cac506162a82a87cddf1b9e17b46d554ed897a0882a69c053073d35b635682ed1ad9103602686af0d620d8c20654198d5a5062880c6af0d62005488054d18542125e35684969aef1ab41768d76924f08842cec6ad0d62249c2ce84ef09ea2f022cec9270d5a53442ce49278d5e1ab4493859d09e234cc0f48aea924f1abc35686b109de13d449354d189e22f926adc6ad05da356a4e1c6511385002600483a6a9933d0c7b682131c514b969728e12a98712747ee868b0de952361e78608a8a7162c7f480c49d1f3a446fa82151d1d4ffe54a94bf15893ef6313966d0cae1a02205c40b0a4e3ef2993c62726b245443299327290619fc2a985a31f814f261828307118d44562de86590d92445430053af8902534a973c3bd0bbd4b764c59002a50f18cc943528b816a02a40418087055e096a942c089010e44da933c44b0b3d482e23b84f1093d481628790ee91db0e4c4769282a37f0e4ca8751678a8e143c9025149810e59e4a9083230d4e4c4c53551458106021c8a45115a9aa18bc1de867e9fd302dc0598089010a445276dd28503e13b5e31691429b73022404392e69abb020c04392649ab345143104d558d8e41826a9c6a3275d0c0e043808506660c0a535c0b7016a0224043928a94c30adcb3c4a5b8c6a177a52bc24904ee0c040cf80c4804f16fc013822f057e46ec89d8301087a057c1f94a55810e022489d4a4d8c6e0e749e444058d5e101251dca3b1781292e220910294833fa47be4a3b86f62ec251bc69d0042021c00880832cf2499c44a49e181aa034c6dc49d581e6049a4e8c1c70426081a493ccef03d22b6a432ca9f17be079c57f456da9da53445b34405849e07ca161c4050d5e1ac41618a80880b1abc35894c2858707a45a342218586050c6ca82c3044213fc28081450286042c2b68865080a167635786b119c22b540f48bb88adb0b0c0a28d6287670574a374221828a050c09c810b0ada58a42ce82210dd60ecc0be42218d621ab45e086af19de2b6c0f488651ab6355c1a5834f1aba249c0b290d11aa608846ac49278d5e1ac43568bc119de2b6c0f48d5703e61ba412d822f2865219687d8da68b3b1ab41768d7f1b263b5c6ad456d821610163568405092f0bb46e34405838245fc1d9d0fd1aa90b0e35682c314a21ab450286b1148a125c24d86af14d627540f4959d09da042c375856d14ca219453985d90fde1ebc1878b69076646ac0be8a370116112c20243b38d5a28143578a6b14ca27540f485d9060e286c3f787e30fce1f2c43786eb0d2e1ba434d81a92c220ecc27085530b3a11142258a37014658ac905817b07ba514c52d48658d5a042c276959d0d62291424d8497140a15b453286af14d627540f4886f0d2e1a6ca468a6f0b6e17543f383071436582cb0883b309c2249c17692e310c9249e34c86e9124e25d621d84430c39249e0de869d10ca031411892dc87671a7435683b31b8e0bb496e81bd046203122b6c6ad140a1abc53589d503d221bc375856d14e6249c0dc96748adb1ab43578a6b140a1ac452285d9058a0c2c18787ef100a28bc4f687af2c1207048bf91ab0ada022c2028a36924f1bac374966910ca3b6c81881c10b6616bc1aa8325233d219635786b11b7e36740f993b300a607dc0148927073d0b0eace84ed0d5a1ac416189f7272e211c4fc89fd0936125c8b38a0727fe15944fd85530d3a) (ReplayFast.packedGroup 6 0x16be38185af2e0216b2730c7b91cc15d56b65843d23755d4e02581f688e311c43414d319a62342c2ac8d4aaea318b42e6822d0c3d5d3e1179110abdb13c4af6574d80ca00ac107849124295d2e21e96350eca1244b44519183b21b449755175aa4a46448ba47e1810e1f82092c4bb02495d265f3855f178d340e6818d34aab740acaad91c6ae8f5ab4174574583ce07a4584490d9f5a24347b6574397a213c45e153eb884a4faa7c3cf871cce08ec7c9574199ee13f46a0573f8e0244d4381416182c205d2b31c17502fa1514b31573da42a083a0b0d1f502c1179e31b85e723a64a82b9dc22f0e8151a61bd946915cd5ce621e8764ae6f1b342b48702ae6b0facb1f573386725a8a1b0c6bb0aae1be2166c36105995cc62258678ae5f13ec821572d8cc2460ab95d6370056173495c572987ba47a2b93c43d07e55c96142833c8bcf179c2ef572395322efc4048bbcae4319948c145e7a3b607bc2f35465a3a65192840c06707b1419e05a96370da64204833571f890222cab8ec63d1ecd5c6e74088df1d65305660884fb18295c6635382bb28c933d669e84fd19e90b3616684e698672f241838c329a5b33fc69646258b8a1892b80c0ed2e010c6e0c9831a82030aec0804115806a0452a4bc6bd292d4ebe35893ae936b189c4da55b3ab66418aabcc0bf2af1001e0c5800687bf109c1ef441f87ee107a93cc06124f15496210913e94bb164452e517184925492755c2371d553e5e0648f969ce70a847394f6981663da2017c02f22e110262188408897f189c25f519d8a0a467200cc02300313abe3198eaea36715048d951558c524552865c6cb21954bf631392fc9f1f01ec7c7531b89024c6a0b0c19d02c1593615d964ca5af110c96b55b3a61e56caabcc32b2af100660088018a52b152494a43e58a860f923b3c3930ecd5c5e0f981f703a649f29ddc533277541460279050824b06240924f83849e3e0ab8ac5490b6541d611d9074ae27016c0c7873483f3013c015922103f20e2c4de431b84e20c6ab88c19f24354ea635093a88c9b064c379864c8a23151c28885acae1f046408b9398a70b0dec27d9384ab0b166428d844507ba59d2811c4750d4a561424e4345868a408a9f6d3ed0db9475e23b91d6ae1b0a1c2228678a62b156498a570b8c6645b23a8c1830ea154ee15290a58c5e54ea39dc6591e7911fe85293608363155c98a411388ee1ae427d86db1352206c40c88230f721f043f1920b203e131423f8599007a060c09a811301b21cec0d8513187b644c41ec5709835e13f42cd51ed8c7a1fac9fc43578a960d5c8f6529ba5361b5ab83c63922d948ae91586d8a06b152c81a55a388f2410c28e810b2b455c161db86cf09021382433c54b10cd5c0e3639036ae0310dc91e56ff86f6516ca0885d088cf152423356fd8d9e139ab7dc187030a20b2b09d61307de5a7406256f983ca079c5f550af851a42ba312c66123061894b7bc62d11695bd62358516ade716fc1c79336ade3337427f8a52934b16dc9fc89a526c95bbe311861d2ddb09fc337489b8c7a226ab75c0eb03895ba628891c2adcf0b8c172828103b55b962db8ae6a5eb4bd438156e386162762b70c4ed20a95b7e31485e696370c1c58d56dd8af25b0e24491c6abcb1ee4af28812880311340668400ad1b16d434492890c3d57ee2809052a26f13d49b04eb786264262745c5f9226d217e7458f051ca23adc7ab8f5f07f2217aad5c4d11d892ade1838ab6ab230c1c55a540ba8162fda96ad2d507a9509eb4683f28003108400041b38cf61bba0a1c14303654e7e35382bb05724a8499b5389ad323dac32e534b8d9215cc99ec66b0dfd4c361c7930ca5eb0d4c1a891350e01385e01780390076385a95bd6330db54a063298f3ca4f30394958486d88620fca08ad6c310d903d607a8114a49f05e40248176a473013c025817aa317462c44751f38c664cfa8dcc55723e544f62ab924f0a393c2667f8d408ad715acb2b4ef98c564d2a704c029046a09fc9ca4e078b9a5b22702ce051c0e38241098f089c0f085c1088e069c0b3be470282151ded42be31e939f27693ff635e94972bae483441b813526793dfe316822f04b93d9e22586749e731fa43ba92b70ba539767bf8f67042638f271cce391e0a3d8c2ca8f5e9c73397471c82131e1a16547bd4e399c26165471c4e5da5ea3dda694cbd5153a2bf49da8bd69a43194c3804101a8de483c18e810103b20ba2680c62725fa4c4c27492ea99f719443724cdf8c6646e2646c6d9215e086a617c65722792b9e1bd85d08bab29742ea8c8d1e7a33ec6444a5d8baa323435c86b310521c041998329185e0c1463d45d5991a1ad46908a5d0d6a2f746948d250d72340434686891cba13b427f8ae719be07a424092791166042c1ba82c72502175272ec6b51e722f72694c6b50d6e34a42de86b91a021acc1db8600991b1ad46468d210d6a2f7435b8d290d7234045738f391ffa337c93c810b1cba4f846924e5d8b7a39727fec6b509fe297279cc6b515ce1adc69486b91a021a2436e881b0fd21ee43b68d250b7a397466f8e6102222972730c68b093d3976a6e94269a570edc9784d1b8c72097a67dc30b17a53356194915c991b1ae435b86611a3633ec2b792b328c232341828c3c94cb4e2453284ff0a023352671d5fb19c53476044843b2471)) (q (ReplayFast.packedGroup 6 0x6bc0e781cd00e2002a49ec1cd0c66448c49e41cda60602ec055806500c20abc30481cd25dd24f68c6930300ae02e4055806500c2073c0e281af25c907360058061015602f403382ed04021b1c1eb83d928fe0732486c50d26b1240e83f87192d7923ae28c83f291ab18dc8b648c385da002a459c06300c239a46fb81391bc5221e2aa87ac8947128c47548838146346a1d2d375068d07361c784728017015c98083a500ae019c03180610036003c0058495023637ac6fe933b0b4a14240e688f7131e04447368e9309823a5a0e6c06300c2003c00d8495023637ac2848dfd0b4a0c2c031849500ca23549d48fdb10361ee4182920b26164bec15b91ff11fe571446c400b839a0e9402b899b00ae018c0308ff91106382c282850f0015220e05c80ab00c601840e2850f1bd6058c03282df2752221cb20831111660bbca6e948f06ea0e4c44184f9130a2622441c06700c63e747618ee921b21304416931890a7019c0328063275247aa41fc4ab2c490e9603280632752221ca6383a52c811b8e4dc8122874b3fdc100c50d0a2a048a02bc20100ae02ec055806500c2220c157962e840308044ae83a5261e25a4371800f003a07dcb5592f329aa250c4888948874b015c03280612992220a100c0570402019c032890c8403018c02b8065074a08023b1c5b72ab9080631d88c304021d8a3b3c5470b591d8e3718fe112d11b8e4b280570dce240c371405780ae25a410088c28947019c03285c50cc2503a02bc05709461d9c7e6876312911d9e378800b0de2019c03192271c46154c99287671205128e251805705da19c437880bd0176575428a895d0cde18f47e944a380ae13b441f84a3129120fe0338063244e388c2a987672c2e25923b3d36928122572251c057107e1d9c25189648ecf152c27695d50b5a214c4ae844509e6250c3b3895911364c141ba855f2386253a41fc4b70a9613b402b86f1017a02e42a9858f09462594aea895d27f220c43f4885309e6250c8e1876706ea256441cc5b70ba1015e4b0807100ad128e27c885280e33f5c176405780ce018c0e78fcd1292015c2a9855728da253a02bc961107e25940e786b5127a3f344a4932b09da1b6c41187e310361ee4282894310a64d3c3788839017a02e402b882d0e2e26a481382711cfe06140d680710946162c708931125fd128e4a1885300364d8c497810b2442128cb3b837b12b120fe0e786e1107e3f0249ec463127a111435a9021128613ec36d90271036154c2ac8949244e4d8c1e4933729662562810c6b52042409c2a985591292141491350218a02214a7ebc46b00c214548404fcd8de212dc0054fc98a8e48127e3c1bd2bf93efe354803704660c027ddc0512ac50be631691fb2405077e35582f903bd3e1e1ee8fd68fff19843ff4a5b871e296a78dc54f09693b3e34f86a10a264082766c5c303a21782765c33b1ed521969c4969922f11ec61fc87b08adb15b44324ec98dd219fa760c08527853af6a9a974917a53aa637585ac9d3b0c1c5874e8180fa4222720c6ab1a2b14bc21d836e95bb37ec17d906889cf1b4c2738e230d5217ea532c633224528f628787438a8e12d2259cfd9096517ee98f93428beb299451e44bd88fa31b222ac6ab006f1244247802a800b01147ff80af249a00140e880370bea3de201bc455008a3ffc0578037249911560228fff015e493400281d10bee3de20fac6391a29050e380858e81bb31d41858bbe808313c427d8adc806f07449d281f6800b0f2c00280371daa0f2c1698fa4806f01140e881f703ea0a0c0e896350bea17a42fd90f708aa0f04bac800502861084022960b00c20e142ee838f01ba021cb8c92a1091a5d34b598e751d9e3b04b2580db0f2e1c9401b8e410496010201bc0372445037606e8261808a06360548ffe81bb17741c281f503a258d42fa90f708aa0f040028143008a582c03097192542487c95083852c6a17d42f482830842017c7678ec11d7a1234ba680dd0102592c06d82611d521e64398817f031a062c221858f0dfa3b2222ac45503eb074402281f503b21d040fb445586c6011403081d12c760224b0596372e960e3c87f41439d9a0b4c7d04127884a19cc22a4005aeb20f341e083cb008a582c0e88061000a3a8c7e68fbb027212f44ea81f70e8617741c7879f111e3f1c044963b2e324644ba58740800b074402280051d96083a002c005079a01842f4820d0286108409387430f3e3e1cb5b83ad097a3c947e880e51a39049e0029759079a43ec7408f2501e604e425e8126828700141e090fb1e3503761c280852542042479d4005aeb20f341e08183000a03740ec85e903ea3a7440087430e7e1e7c3a98fc902863efa7e4c5e90c323e1a74ecea71d3a1084b0384bd2d71037687b9093008a43fc2ee80dd1ffd3e1e2108fc881bb037412d41f58da25d641e683c1008a4e94bab860103ea1bb431c86a50b8e12bc1cf400587960f047dd83cd1f9a12f4bac8ea3000a1d0c3cf888f1f8e011487b8fff21fa02bc733924d23121b449758f86aeb35d6407f82bb03a201147ff80af2eb64932bacc0452eb23ffa7e4c3ad2c9612f47e45759808a074403080a92eb15d6e90a81f6aeb34a840fb5757aeae43fe02290feaeaf4e941e092a8855b03ac1a682ac9e4f3c9c78d85ed1e195c862d9819b0b595c062df97212ddd) (ReplayFast.packedGroup 6 0x2c32e49a9801644d24cfc00b2a45266e005963a932f002cb39431f80160c7a4c7c00b2c59262600591ce930b002cb1b498380164b2a4bfc00b21c925ee005951a92ef002caa5496980164a824b0c00b2561257600590ea92b3002c90d494f801648b24a4c00b247d24e600590e8925f002c8cc492b8016472a48bc00b205d23fe005919e91ef002c87848ef8016402246cc00b21e5234600591069193002c81840c580160312459c00b1fc500ae005802a915f002c7ec48918ca608bc09186fe8a7f0ccc8ae450b80161b042b7850b0a7d222e0ae94f8910b3b141714881840246ea23fc55508fd21ee0a6920290ef1b340e4487580161b249a590de8d171a3c573468986f64e14344868b25261742437d4b3277d215e27f872a90a7002caf994d11aba4a8c34c86970c62194c69089b504521a0c4d786fe8a43028cae8817b07ba1482426c5511bd9211e315972c908318e4051825c8bf3002c8b2919f2829078613e81e10bf23e9a091d153024612fa41dc00b0c4e194c33f810322a25b0430e90f30d3e3482414c00b0d924af49a587030c760a14a0992c68e5f0094a44472ba9664ff22fcc6a106de34548ab453f8b5e20a20afc6c9258902560058e6b02be471c1f5862705ee3a2c310900908d202548f744a3845e5364b65441388260bdc73544138c560facb6486210b8a165a129c00b006e265c01542238d56080600585f8839f198437241c98ad21bfa091c5cb1c01047e2a190e28207189c39740bdaaca3d9a05dc62b1fe2471a055c66125790296a72817c80cb00e411f81c9011a1cac1114063869a5a8202bc0eb2781007610595e0803703e4099400f820604ca005c01b001e4154005401b8402003e08f801d00160194031800f069e02f2007c057001e22142a380a526ae007405d80ab1f9222ca007c0a50036003c24a811a814b015c420800b023e02940e08e78814b047c00e800b00ca018c1a48123014a1a741744123803a047c34b80a5801602ec055854b22fe14fc05286ee823f015c08f812310f502f61a682de803b015c43d8057017a00743578637060e220412995eb023d007602b80bd001e00740fb936d2c19048e129960c817b0c3c43b40b98aa6219a033c7ad1ece154caac405780ae253c08f884704a6213202bc94f023e015c0e7800b0172006c00781231306046c129841320d220ec47b88d10a02019c19492b30aa602f40d489a90d6e128a05ec5511192002c0ba835522d20a1c15088ef08964eaa033c8d9039e02f405c806711fd20ee4a7811f0246104c1298983107622ba033c58b0aae019c497483b80164be41838917214e1ad435b893912560ca476e44138a8a015a129c00b00ca018c15b831d05d1018627a932080af015c4a7811f1306048a02bc94f00ae018497d800b017a02e403383b30b15018602b81a9129e073c12980611076215c20988749077018412980570352253c0e7850110a625fcafd88230fc6166c4a7883b00ad214e4a781cf00c2094c02b81a910a6104e35a883b1351019e005806700ca018c2094853839e14040d4883b0b36478c08888fe9077002c033806500c6154c209c12310a61b4c8f5834b26e10186005805700c20d3c4bd886f0036003c08d883b11ee044444840618016015c032806300c20b7c1a6883b1c29094e00592ed04a6253c0e7897b0016015c43784fd03520d2c09186cb12ee1c0c4cf85530b361f743dc955711ed094e00580570352253c445834f0696094c09181cf09f602f405c806700ca018400d800f003a1b2c4bb870320d2154c4d4859b0d161f748f187b9021612740bd83750c120f548c284130ddd222e976800a9077003c00e895903e1094e45788d0814b094c1554057929e02f400d800f0246046c0be883b0826015cac786ee80af05f400780bd082602ac032801d00ae118c94786ef014a07dca68948c80af02f405d80ab00ca0184007801d08e646ac15580569077003c00d811b129e047c445883b12b205f403280610c12002c032806304a61bbc34e90c7129120ee005800f0036046c05d80ab003a0aac0f8883b11220d54005831d12c1222e005817d067e02ac0318061001e007494781f712ba222c05286310dde35cc6c78d572c7235f24aeccdf0015253e005894f08d6337c2a5895d129d25966ce86ee91230194030889112ca379c1088de892cb084c10b8e8c92bb002c05c80ab00ca018c00d800f003a07047e495dd0236560c29f917f0d3a1a5c34c80a505d2239490996c920d1253e2a5894f12b92586183930a92bb0194030801d001e07c405d80ab055618224a7c00b129e0194031806112b218b4377869d0d2e0ba41a4860892b3003c00e91852661253e4a495ef017602ac0328061001e007415581f11c29252603280632b51250e2a591fc927b1ac42a39176912301940308e831bca0854742483b817602ac155806500c60184007801d108e07c4448883b1c092246477828d1121230e1438954916745dc15546e38a2a415229fc00b0156003c8bf938f229a02920e6c53f238101c62a091f080170074007800b2606019403080ab01760a9c02bc1f10c11002e0389303017624f405c81cd29a24e4402b89430016230c031918d00c222cc1008df08017002c00d92210dc60bb24a1c06500c23c1470982131e1901c60e6893d29a24e3a02bc057231a))) (q (q (ReplayFast.packedGroup 6 0x3b421954018c52590a9fec62d2c1d37b605b8dec9abb54846ae4c1f983e13c427f8a0e983f283427c8c1ea78701441cf53c1826e3b624a7c4ed0b6617d219ac337066a253a25ec4bd18d54efe5df830718514ea6184830f171129f653e9532a2f345e42c089b89d3b3a7457c830916f93a761878e9c947f28fca7094b6a73f257417d5399945a0c2c501452186ea1482810c6cf06464084a8b89e48303410c6c4818129594b3e914943f173948a618292ce980f48a4603830717314e4663a89c119050ac628089d2849f093c15853898a1215ba818c5052e09070e0e19030949f57b466c84ff149d4e1e54f84fb15314dd627d84f1178d21d65e684f91405116e22d846d137221d42ba96a311654dc65f184fb177d4da61c9954e9a070e3420d44b5872a013c25a4cf999f2340a15ec2bd233d4d8e5ef84fb17753026183830b181133a667484fb2b914d5eb418586952711bc549465d9ed619748bc4ad5a8f22b52382c6fd0e093c4e1878309170939c667984ff14e12c76a498bbc931f3c4c4c74b0b9ce22c72579cb17170a0c24580465b96163aac5798af48c9b10bc32646058cb618129a7cc3109f2284a711c6cf076e388c3034d2b8d9e34aa9a1d5cf0b614cf6582830917114cee85a8bd8a66306dc8de4b17860e0c3c58b532b95120c3c5505325817e544a916c6af0bb648b2990cec51bf60ba298cc6b90d6e2f2a7aad6b51eaa1bfa988c7412276199c1f94a5f94be4bc2987c09b082d4c2e8cb906d03e2124c80653039a365a52672c04b009e05f2531c1a505d1197e19c865f0e99290e5318ce50a02290a980c6292d4d4bfe36d881b0f721dd497dd401058d4be61838aaea5eb03fcb124ac7958e2a92782c6371e094bce05f80ad05552ade55b8aa4a5df145c8984ad1815e030c239404180822b42976c6af0b7e123265fc4fb09e232fa972cb8306262e5a846c1d921194b2e0d491f4a58f19543b252c595860c2c54f52bd96ee0c3c5fa52b187264552953c20f2c6a53aa950cb9325270c145bf525f860e2ef291fc651240d48f61e0800525e133a667484f519b948eeb5a867ea45b12943554981833e5c922c6c55313010f961f2858c88d309d416a445988d21164062502f8d9a0cec8175229860a0c2c5c24a5f800a0f5a51fc30b296d263e52f84fb147d0e0e1c1898ea44f0ccc3668d209a07340c68c522389125a7290fc46b23d52a4e152868694f72a4c183830f14f52a4e549830914f1486ea6f8a9ca43302b4058858aa42702b4abe5205864e0c948f851fb8d62120c3554043872a010c1ed44b18d6222bc6fe4043808612c28f8c45d08de03128f5c6272c5133861ba901e99af14dc37586aa95ab335c6704ad195a213d456a51e3860a2df28edc3390189473e1978331018947363748686a3970edc2e2945895932aa41858ac8910b0adc442519f84b25d4c12d51998ab22d4a8c8c45f0189135e35284d70c0141eea68907a895f004c04e9662895b12b4257518d8d6a155c8135189a31227dc27c8bb4a31313c427f89f8a2d35bc4523c4f109f2291a684d1691a121404529516989ea570a8aec3071889455e0d380c49f7f0e0c01544c791663efc062411d874204742635153a566110c79e51358ab2044a273c12f09cd15be2b785aea20f0edc284915d0ade501c27182dd2d0943fe2b292a687030e0420a50f397de31561838c54a1670e848594885910a0bf2878c307214e30ea874c2b721d20bf22b3c56707de14da875c2b729f20ccc874cec505d143961059684a1bf1ac42419307072a0e0c865c5c51bf919ae336866b0189431e2a791e4a12f0c9c0624e6d86ea556a245c48b1cd9420623c908091870c44b4640b98382152c35a80b90b660c4422288c32135424e37286630cca0c7caf880c48a07140cb8f508987e21872843c0a30aa205e21abc1c124ea0d5c43350818aae561205cc0b926b914862a88520a0d3198c33280c4a07f198c97084392305048e32986270246348271dc2a5207d11fe35883a283c313d423f412383c2048a2d7c5af0dfd24b62a38483125a38ec2b49442a0cf1114b4f505182aa346a819c581018940c6b5180c49e770d3479d502f8aea1c0a810c6cb0b024cf2052c0a502f5401638190050e01402619483549ff30adc19995cd2b8e52aa7f1c15d05f13f66b869200908f0fac4234fd784b209747e9c0e1055d3f360cf95268e0b15d438296950cb91c16152870490cb432c4324705919219743824fbf838616ca005c00b1f7d12ce00584b28fc3002c3f04ec180163b02273c00b09cd3f06005969a88ab002c22a4037801600da2d7c00b0b5d17ee00585fa9f4f002cb954f9d8016414279dc00b2e7d179e00585e69e1b002c8334f0580165192774c00b2e313b76005970e9d87002cb094e9780165c421abc00b06ad3a4e00592f483f3002c0fc4e8b80163a2a746c00b2da93a16005939e9a3b002c68e4e7980164e62736c00b2b9539a60059032985f002c61748658016219270ac00b210d384600592189c17002c84b4e0580165afa700c00b2479295e0058a5693cb002c4f24dfd80163cea6fcc00b23b537de00594529be3002c92f4ded801658c26f5c00b1bf137a600593869bcf002c91d49bd801626f26f2c00b2aa9378e00592289abb002ca9f4d1b80165aa24dcc00b2d3126be00591cc8cbb) (ReplayFast.packedGroup 6 0x206c3f493ad16da428c40d87e91e260c3c15b831d241e51bc1d98155213634a413995c51bd62f225b6cf13061e0adc1d98bbb17be269c6944b5d96da2c045ae95e316ce2c5c23f961728122dbaaf1c50f017207047e48b6e96bb2c04851881b0f722d1caf18b6713ce555c58b83b316b9578e5a38b012146206c3dc95e316de279cafe80b8abc7578c4f3880f16a558b6225918cac5307a4582561d88fe2faab0bc5530aae3cdc5ae5613851a5cc2b07c1111e714e169c2837b0ada1762afdd0a310361ee42a5932b15020c3c54c8a9729665b4c1bd84ed291e02e411095fa95031fa453f8a7915020b161bd82c4ac1b0edc28496fcac0f0dec2ec55fd901e14245a955fba3822a9251ec375147957c66d38dab0426358aaf6c28506a9578604280890a7522161998884abbf3d5c3f055dd825e5b9aae8c3072b970c145c74f918c763e42963c5bf0c52188c9638740986f0c1c61b47078c3a345438355c98c763f82ae1c20b05d14fae35293eb260d37ae93a88b321f1163e6f5858f08da4ad29e0c6d3278156a62a7801302320292ac7c54f06920d3c0bc817d022e2b722c7d46f02aa0ecc2c7557d891600ac35483b909d555e6b0e96ad05bd55ce2bc92b2a6070ca479e9153205e4c0ca07556586521b347495563872e0e144cf55618c524c22aaecc2102222842761d22327ba15146968ec31a3608a412c5559860e2c4a99dd33b177d555657b830916f55506aa08afeaa4f2084389881b0f52549aaa7c4ff1405552e1838c10aa7f4d2c33086c92e5a07243b2495f8d5e18a44af5535977e410c5ec553383420312a93c7f72dae3d9a784c4fb1e11548e0ec9560aa3b13fc437551186f62d4aa75c0ad2ae517ce2f983d4a5871b34a7542f7a9ee0ccc36682f7230e544243cc0b3010e02a405a80b725863ffc43c529b8d724a6aa8dc97f08354fbe043887889931c0438184c92d1121e60418878a30f1b348c393ef05d1341e9e183da90f3341c3048878aa2f18bc891551394aa503aa75c33b025a0ba2a2bd0fd21ee096a7abc0ad2a393d3e36682e921ae1c0a17bc17505ee1c0270bc51728ad1e4e7af8e511e9e3d5c70b879291230f9c06244bf845e12fc448545d989630ac2778c38a81f19a433380c4956b2abc55a8ab30d122ab29a7c7dd100a019a127c04b049d383e2808e0e996b18cc65a4b11962a2c344438b10a4af189c92b432b86565a8a661c4ff142526bea75934e8c4b19842e283b508761894a0741c3838626ba660ccc1198533bea2e8ceea9d7140427a8a0e95c747c48d74adbaa325ac2020c04115d62b8c2778ada998313bc66054e5851a48aa05ec0bd24cd5126abc923499cf339c1bd8cc29c831b2431685c501563904b9651318912512220cd2db083110fe21f9130a9c3188c30e8669246939be36682e32d5a1c0a6f7d31106c644ea436ce6f1bdd048e41d812310da12fe34f84be846b0dd49414143846a1e3c05f80c30cd2050c38354c98c3e18842e583f2a7df13641688702a3bf16d48ef53c1a9920bf2844cc2f0c3d3f966828087040242240154e7588865bba1e9c3d3082921b63138653020619fcb35802910d9048e32981230dfd37d63158fe49a270dd47ec456b8ad60312527ca4f1a25237e73a88df1be9492e2a690e28c1b1734100860d010e3412247c15d0a8a123c1f8853ca2f7066475850b9a5c6492a704c5cb1c123f5230bc0af016219ba306c2010c2e183405a917a875f0da41d796ee9a7f18ac8ac8d3f0c3929be6718a6e9a4b42e46924a6b94d617ea8bdc5cb1a0a403c3374fd587d24562784c4ff14cd33d643684e907a129deba08a7694e733d45394d2d87de45ea676c67719d9345e7ea8cff99fe3c2469685551a2d42a635186a92151450e8a193ee9d4f3a9c9e08e369eeb084c7ba4e75ae36050409d8e74a7df1714245d3ef091600aaa6cc5c5275d5356b31835491bf237c70154c99d8a0b7a7cdcfa51f360ff47315173ad8e187a69fc27f0469341630f86210112080267ecf251c6e04ec76c4a518c6a45ca522ca511a0a34fc2af8a4494a333f45288a4488b703b423941c3a696116c2d997210696070a4d7c6c92696116c74989af0b6552fe2db9468a96f37e44c292b8a9570e7408c80708fe71fcc36c549386665cda73cd2171cf237f2510ca210a0213fc637548f8fd21ee42e8868b8d1e1282162c68b058941f62258f6724ce1eb433c8e7f04ce061c83e548989e221baa3cd043216a14860858520a853021c041825c97fb0c1c5fe537da8522e528a2c637228d32d68a2893926fa0312659ccb509ea32ca9bad375176a13d45dc43d39d4a0f4a25ed5df097951b62a391bea8cb0c344ec545997260c3c5914a21944213ec513545393ee13ec4fe544386162ee2a1fc68f286d505618696e296af0a2c5ab5413851a2c8a02bc88300ae2102414c56910514fae08c81171bf1266e900899b2c554e26a5f93ff03ce2bd27eccfd911054b969728be6a5eb152c36550338b0640ca365c6cb271138ee3188e3a89af1b3c26b456f8d9615ba344c4fb0d11049e06d8126a3db1aec8f65075819241d2000c0d10001129e25392f4803b172400e42ad84ee0ab26f6c0b11bd9452613393ea94af020c52b4977a29225da761c4891d85501e01a918a9d1b021c74640f5828a03d26f8c5091be1000e13780028867)) (q (ReplayFast.packedGroup 6 0x70485188210ec2206c1628567050e0c1c5578a0d03d23ce410f81411b1d159eaf7862d0ebe4be222fc0b900e201549d6862d2bde4f7434d845f0532159c18386b5184a43c450a4567a4ea152c2b3856a88bf57bc316875f2b2102e602a92752bde1a7434c80b884370154b85805500e218cc466821b0542428c40c8fdd08be29fc51e954b09f62a041838c12947b428c40c8fdd10360b141838a0d147a308253fce73045218cc9ee927f05424c2434c89b5018a0c9c998445f80aa01c422f88cd0436580c52bd0a310360b14b274a3d8a022a02466c47f00aa3abc87e821b0c6601c422f927f0542428c40c8fdd275a1b544c7915d1502564446683071875233676193090a2e35846dd82171b45086e10d80548eb35b2cbaa83f2858b1fa4162440383d25a92038c071275a2fbc5d980550c5a45b45e1837b140e13fc9f640b98c5a4f749b68f7f2eaa295c2c74071817229fc02a8071080623a45d488cd0c5a428c40d87cd067e1d645d18b7b226a2e947618ba7295a155c178935c8807015431680b914fe01c48b6840291d31ac42a791768b1f08bc25182ff2d5e10f48284403a146208438986b511d2100c14397311479100e851881b0fd2208438988e9150a18b43dc87a90d6a096412f808b08060f742c7863b1ece28f22c7c58f23060762201d1a508060dec5dc4a858b6e5404573844b1771163e474858f0d1246949af8bbc8b1f2ee45f096d30b8a4fdc5e340b994fe0154038858f127a02e22c7c05524ea152c0e08a7f0d6a2a5c5d7862d2bde1a643af82872456255431d863d088a187c5428bac817349d42a581c10d6a18b4af786990b1e02e4276886f15321d7c143922b12aa18ec31e84450c3e2ef4542d2b504923ccc0bc81a11a351d7e3af909b04be0b3c87e95f095034c8ca3d918c94ff0154150863327ba49fc3408c2f036e0c9c1aa4a3d977254744fe445f9ce60a8484d831104fa0c9c9ae8cb50aa6117c95a49df8c765aba3acd0a310421c4c35a936d045e0a1c3ac936d050e08bc85188210e261ad4474922b24f65cc431e8be091d32f8c3448bbe8eb32ebc93d922b0c7a2eb22c7cbbf2a3a280a038c055275a428c40d88210f521c4c5d580710d62153c49e8bdf0c5a47045f5973108963d9c14395010c76097c5f483f7a3060a3604583dd234901c69d68bab11d2428c40d87b9067e2eec0388bdf26c644d45e4828d17aa18b4761428da34246341fb90b480e34eb45dd81c10a9601c45f580b913fe14245e48e2b021645fc0bb90fd1d8a237a10dc2a126d901c62a59275038218cc23591bd0b624f7447791ae80ab015458b828d293601c410d830f16d652545bb8b0b056e51bc0a683b316ca5364ae0428d962e01540388aa92e8a086c5f3949517ea2c2c15b946f029a0ecc5ee94d92b79086e02a8b1700e2151c35891c10b1e2c2a038c07104360c3c59f421b80e2526c1878b4f06f617643f787bf043613fc4f7407195522f0c5848bb306f64a643f787bf00e2086e1bd963310dd01c627f8a0680ab2c5c35a89df051a0c3c3ac805514fe2cdc1839105161a16d4a3783b329ba053451e40558eb20c3c02a8a8714f60ecc23f89c9150a574c280962c80ab1d6418790a310461f8c40d87e9060e07a479c85d902160dd403893071e361204276847f00aa2c4c5888b1880ab4c1c24086a10a9e45bc85188210ec20c74907946f21d208cc0fe84b32162086c143806900aa05941aa4a3d966a468c599475983820c3c3ac850f1f9202e45464759a146206c3f481e91e7217640858a3c851b277c3588495214620843b0881b0fd21ad458b8a8115f2153c5878a9703ce4a649da8feb0b7216ec8e08baf051a551c32190b1043e082401a93290eb12c3e85188230fc62c3c54f8a7b076611fc54e8aa50aae272c28087ac961f153c35890a310361fa494c837523821daca9790a310361fa49da81e706122c3c146956d21622f84aa081fd0da20c748744b0f97122f3415b83b32b8a2f6257cc9df0a8e2a0435891c10a1e163c05c93a895031ac485188230fc620843898af715022bfc2a789d90a0247045828f670f5a18f42a98559160640c457d4a818382143c7e480b91609277e851881b162e4eb457c830f13be2a0418790a310361f343f486b5060e07a488285d90d1e2c3c1bd8b37161a0adc1d989a716692c3e5a28b0f28de0ecc0a6925d1685277e58b93ad15f20c3c851881b0fd257ec18381e9292a3ce42ec8b5d06f6277a5aecb49161e487c2c74af9a146206c3f486b515f22d745b68a97270a2a625b6d0a310360c243e687e90d6a079c94c8feb0d1e2db41bd8ba92aaa0adc1d989a7174d2db65be8bb928de0ecc0a6925d176d2d7657c90a310361fa4afd9299276a0c245ae921f0b1e55541bd8b7c8b1f0c74907946f02aa08c484d8deb2a32163a5aecbad06f62ef257cc6b515ee2be443784ff13b12c5e9d695a1275a2d7458b830f162e2db455095fd0382143c7e480b917d52db6851881b0f9a3c4c18782b7241e51bc1d98a6102aa2eec0a694b1295a56fcae28bdf0aa62f24118854b25992c5e5808b6d168e578c5b38b17056e51bc1d9814d296253648d18b5296db2c0435a8b17076652eca584b5da75a2d745b68b6f26560c3cafed0a310421c4c5d58bdf2c2658725b7d3ad0a9e143c0e080b921de0c3c5f54b6da146) (q (ReplayFast.packedGroup 6 0x412c8214d499a923622824c1952dd53d5e2a990289a9341248214d338da63d5a663cd49198e34ca6a2c6ad2be5331ea268cc71a1a351422585592a1142c65b7920083f31abc9b48481233a14148cb900d03f1423631d9550a0a316fc8b9503386ea455280dc3752b09266635d89989feb16fc77c4fd58ab2262e2cc898b27f13f260e8908c9f772e640d789fe8bf7177c2f080530bf5076e107872f03b53ec63138c2f0cfd3e5692890ba9f2311e489e4f838da24c4c45a89c29edf4804b15837507ba1f3a547c30f151e0c1cafa8ab89dd318ec37293da954b320c4bc8cae83d70a441458b0483cf079cb148a8c83cf079c0f58aa49cdf486ca6f81e715f90e0e35482b9095a0e0a4e4cee9139207a44ec49bb804a0ae473749339efa18f44c889bb0fce1fa41368fdd100a4fe433a86770aba24ca7abc2bb2c89161e8a9858725653d3e28283b907053cce2a781191f764c1a792c3e72ce90ee608c8395260d0e1e1c8809f25550dce2e283b907d20e1c1b94f1b8aaa2f6258dcb1b160e0c245c54b1b861e2c6a34ac4770d7e1a52654cca906162fca656ccad06162fda789cbe5276e2f0267bccd306f633da43ec6cd10f93c2615b83332369345e2c28d16912318c48448c2f11213bd631591c707d63582774c1eb2b2932fe78c89fd0f5a27d2659ccbf1965221636688849dbb269ca544ed98d6a519a767c2b71cf13b0e2e793889d2741a439c4e818c4e4222700cd050c4610f47004e7d8a9e1b448f283b70a0a046476e860704160e0a73ac22d04a539ce04e95a895c730bc5714663a7ca188c331836e9cdb1a74af54e37891239b243ec33310f926f618e887c87070e0c4de43998c560e6432b862b070e0fa4b3a4e2b8aa2027c9e54b6f814615448d58b6f02f1383e2a8809f277137ee0ac83009bd31a94100815b1cd5358673a861c9abb0fa40154d0794420c2c59b4883814618ac2a880571082220c8d58179045208b49fa80fb055e4a3496c841a99e742f40174b5d8c5615449e98b5c999f06dc6f142538a8a479c1294cc39e12552265ac48914ad3156244955a98470dd49f64bb98c560f9c21b9674875f0ec41d74b6f81f658925b6cb171f39163e2c7974e96cb18c48164b19a0d22c62232c3eb0c56026423291ee96bb0faca964b3f96d20c3c59bd45309fe14045dc4b198c561ce4448c61d0462224258bc02927d12c46af4831e961f383c6618c22961b503cb574af983c60c44b4685d29483208c3f188210e26206c3d491ad20f9002e0ae854523fe493c00546578cae267a466c8cd199d0f960f98054866b290495d41dd9f6217b47b740a183ba143c1f2409b8c5608bc7bf80a10136159c041897b1aba513c19a940f07ce188232bc2331ab9116631c854307d6047c34d86990a6e465477c81a10cae30bc22c930e956b02841c892aa955f18ec3724a85a6463e44952409587d65b2c25186a501290f961f5862b090645041c691b31cd606841f24a7f8906295e77c91c70c764daa327c7d70c9d28f62ac87ac919b34ec3448cf291631ae4a444879a05e1b34a0786ff0e9a15cc8ed483b8a06477c95c479386f61282255c6cd205e194c8a8865f09561bfa3afc21124551cae28c84e88d472f9c5e186891765193673e954084af18a412b45f985764b0a2b5c6b12495159e2e58fd48a673b3c83044ab8c6617e221fc2710c99104e06c8ff4880b49bc86f43f78d9a43aa031c27700c5094eaf08252812b025420988b0851b0624740425781865c02112c6bd2629087e15c8ee88437034c1124103880a3e0a02ac05526f2040a0b0d02f1305040e02a8f3d043609e48a986d5020618b40b08de9036e24bc043825c82c318b48b6829f1e7a09e4194915325660cfc40b89e520664c0c0d081a50a2e17d476c8ef51e4a03dc8558e3721ea405c0ba410380aa086c0818f3d275a09e419492b30d9a0aac92c92f3037a03bc07080e71d26087c12b943d1eae0584146916d0c1e563a0b0c17d02ea05843758dfb029e0cae23482e8851b505c9e18d07099e0f5212bc32925661b3415b946f0202548c7a7932105d213741ec421f80aa0ca49d6810304363cf413c82ab01ce038407781bd050e18ec95986d50a3255cc2a283b32e6e47d40bc8533043e29ec24a843f09da12ac36e88210f261c4c33b96f91f29087e28b843e84370154194915325663cf41aa950d036e1f84a7b821b065624bc06282571129086e02a83292a1a3cf41aa81b7281e048e008887882074a0402a40b99076040c329862705420a74152867f1c2a0cb4380910f0d461a5c468857f2036048a038c4fb00cd015610d821f00e202e402a845f11d25a041838c4d0d1230b205cc21f043601c402a893d017257bc1838c1d157630b40f4872b09e2088482c421f843601c402a93ad08be315210dc05511d201542b5821f043601c49d683f7051a552c183856715690a369d6862d21462084389881b0f521ad41628a57060e4efc55a8f672e62441431d82870b6a097c146861c87ef01542b5821f043601c49d6915d07ee0c1c60b43f78c5a428c410871310361ea48618f672e6218ec31e8287060e313c1fb825e8ad7015422fc62d26da3dfc9ee8083013a163c18f97550d4e08040ac9202843f015449e80710172117c02a821f2a96159c1838aac8acf428c40d830703d2583c505421fabde) (ReplayFast.packedGroup 6 0x195461788c92a19023e9078233056e024c97e8f0d063a0d4c313916d28de05641d995f5020207ccb3c933305de0cfc30e86990d3e40b410086ef05d243a402a802d02da05ac4bb8167073610740478f351eb23d347298f0700ba09b40408318811f107419f8371011e3cac7278efb1e8e017413780cb09b23d2c0c384290e461d3c97b81b50b260c3c42f44d9896e14a426e8f49266a3d12047c4b70ce20cfc138808f062e0c6c0c28f031c8e3bfc29484dd1e024cd477e408f84e210743be87850f061c943c3864b0c921bcc26c8f2d1c9a3cc477b808f0a520fe479744d984e2107402e85ed1ea2020426c8f0309ba3bf226cc1850e6a032c72843719d0e3a247418e3f1cee09c4040805d063306140659180820357d4080940085ef47d4b3b41018126483c30c95f506e24a3ca37852d020202c471d83f28203024c947946f0a5a57d41b882b72cf20c7408080c12de60fca080c5bf1122102a049c2f723fa040417b95f503e601540498da721c5024e08095f503e6015417b90e3020201549078233056e024c78682312cf257d4a37831d1b9236ac577826d06321dfc3ad936724a257c456d8dbc86330c746e486990c56483c11882ef067e0c5c18c8193030a1bc46ee8d951ac206f468e4101abea4ccc08086af099b07cc6d3839b8736427a080c2f702021bba0f3cce503e1040618e8093241e08cc15b8f0d06a6040487486cd05ee08c4afa86290c1e18ac18e93330766079c84d81c1055603bc9a141e783e6331c2c28cff1a2e3dec7b18b7503ce535c2f689a48203483c11982b701263c341a995f5063a4ccc369810105d204c44de8a8f0c5218ac30886ab2572133426c886711c92a3e17b86ee937b483c15b82f723ee18443774353863a0adc9e089bc81270bdc90782b72cf257d4a37831d06a6024c54786e90d5e460c57781f320d20154a869171160f03bc20b4a8fabea024c17b91c903e6438c02a4613823222ba049c31d28de57d457783b326f20bdc90782310126426c0e082ab01de16c46f595ce81270c74a3795f515de0d4c2e282b72cf2024c315963f1632543404c8e0b2519024e999831d28de57d457783b305ee483c049860f0dde45b435788e481274ccc1a983b30b8a1b4417b920f046208cc15b96792bea39148c188e50dd21aac45781190c2603140de809302f9184e1da92e086a71b449078231056e59e4afa946f063a184c1a98aef207e0312472d1ab151e0e6c42f830f16e22d3459e958916c5217e5d88bc117b656245f6439b8736423ca738b0686a7483c30983b305ee483ca37831d0dde1ac405881592a1a06f48b880ef02fa505cb12942685ef0ecc18e946f2bea483c11982b72cf205b40b5816706aa54641a985bf0dd6228c37682b710be41b40f883f300a64aa478696ef05ee0fda42fd5632dbd0d4e18e946f02ce0d5490782312bea0aac07386ed0dd657aca8c88a3249245b40b5815902da08cc15b81f300aa34e436885c50d560dbc99981f3063a0d4ca378aef11ca0b4c46f8d4d10bd23963689685076e239269cd46f02d607cc18e816706aa039ca8c816d0dd60adc9998f0d25de0bdc30b92191a722a3e5478aa69a7338e472e8d391a7a18f46a051aba35646ca577d2f327cd0e6e577908f16e10e2619994f929ee05641cd82330c6a37e41c4899e9a9313f46a4450b8a96142a96cc2eb2ac94b360f18054a5871abc31793091fda21348aa91f5258d43a615b952321d14a6658b8758a5071a443b652538d521a84ae149b18d424182205c0890c5e102ca0689b107e602c40608fb0a28f07bc0f6802aa1131b1c176432b8d3e1a9c195968a94ef330c53b49b18c5e451a3b2c9cd060e272a205d155275a014c2188765081626c41294cc1998232ea4d8c62f086245543b293ad081611bc92989b10d4202242df81d32cae42224d8d155275a014c35780890b7e3a1423789b10c5e1aac22a84910a6a07440e993732112065c9108174a4bb48dc340525380a6494c0f6825288174554205928e85ab0a0c16a82cb2d11496602f8081084e1cc2928c26304224d9a925c17d02f203ec75d4ec39d864ffc5cc81e5165109ce376825d04be09cc9d1523da47a4aa25a3cb47293a2eea767ca611d9d349635891dd2195343e3688d0099f3349467c8d0ea47748ec1ea521b88ba3ec28fad1f503e5384e09e813f1c2547d60e9957f22a947be27a94468b1f0c8c2c751dfa4061a9cb6551db87ba147a12bd13b04ae48d27fec4ef0ab211dc7fe4d0388c2340a8d9ca0517ca13f45e051ab861e2da28d0c307161d137e26c84df2019467612381f2950b206c40c87cd1fba2a12083c2f5020d002639e8795098210ac004936ea32b1cbc8064d2599f234920ccc19903364ef2570c0bf15c12d5e1b58f5495c302b41574a8396ae2a0c55f828f15c12d5e5ab94131905404e0619012a09305f4824817aa2bb5bac05f910ea27b4b6c1f9510f81d60aba882c27720792d5e1488b56a1eb39ec70681371d59389602c805f1c4943c621b866ea1871b34194957925653536aff89ec998f331c6a645c38b86430c94145e5872e0e142f28968a1d70e4c9f585dea1bf5974b1a903c9e1b0764b2e82fa8b831abc35285c11e190e6e1cd96de9e1b1b4c4c295dd005517960978d331e1a083a2e1c6370b8607b42f250c38d4a2934457504b8aae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x122477a8699023d21d60f08bbf09f629fa423cb9d03c22efc3448baf17e251f440d87cd0f7213ecb6e933b06ea0c3453f8b04907721d40f08bbf09f62fac34486dd175e206c3dc85c5151e0dd499d8489108e20ea547c1e1177e13ec5f586dd10361f343dc86d50d122ebc0fc8a7f8796028c9558bd890eb07845df84fb17d61a2436e8baf10ea0dd441187e303c22efc27d862b26f217145fc895f18aa2f624afc479150921d60f08bbf09f64fb45f5483b94ae2fe20f0c1e125622faa0f0c54f0ad61ac40f085cf00aa45dc0f942358da612042a786b10a0a47941dc8383022e088a0f0c23517c62e740f08bcd140606bc28086dd10461f8c2cd85530ed640c41ba92c117e107865ce823517c613d49b088230fc6280c0d781e10b362f642a9848323fe4b3a11ac23510ea20eca6c823509da151c4798382907720eca368875046920ee5f8823517d64b041ba8a8e846b257c5f5883b17b229fc5ce823517f2524c914423590762f6424182350b6a16dc5f886d123f60adcb024235846a51aa53fc08f0d624ea4af78b049077151c3588adb17f2250c5f5905310764ea453f483b90361fa415b883b2b8a2f3256dc5470ad623cc56d89430d9a40bc8a983292d2e01544f281f295b72e74358830d14ff45dc582415b8906056c53f91dd04012a3e281887494eb1ee43e695a294e718a4a9f915490fb21f4b344a43866659a24e9cf8713f526f63f589ca92ef28147f0886186220c4c45489f0902308dc81e830913e21fce19185c08fab27643cdc30913e10db68d390f70c5e4cdcac5836d24751c4695d881b0bcb1ee4819901e8b8350544f9458d862216344268a048b1b16344fc86bd0a8618ac9e983eb0c56471c7358a570aa63b14353869f0b8a1bd4174863b03b218822c6c489238e21342a98a05269a18ec52b973514024fe45b28a028ad30a444e544df8a26534a0ead51903a90e1e1c38de91969136e2a8916f0d1616348e343cb88f251e2173c6b70fe617c216fc09d04b50ab6156944318dd0ab6ad68b452bea5942135d1f11272469a130c5451fc507e60fc81f305da3d0a0fccb2d1d8607e41488a7c83f30aa41768f8a83e3279c4ff81e513a5079e49581c98ad20724142870283af145c2fa8dd883ab0aac4dc916080eb492c38880751d81001e0f380071eda063471481d503ae398c1308f8483cf063400393ad14aa34cc36986af009637e4782906d03e2261480682e52c7a136c1ec90bf07ad075e0038d2b275a29540e9826a83ab001c69993ad031a58bc0ea8e8d246d07560f38131000e0634b178e291a564eb452a8f6d00ba34cc36986af1f0a01fc13481d50ce218bc74285e7102207e413b8063244247c40818f151d323e9473192330282104c4bb8fab1f36137c2f241d583ce001c0c6962f14aa1b4c9d686af055a005401481d703aa474c80682e72c7a546426d827722be03bc1ec42ad800e34ac52a826b8bca45520f3c007031a58bc9d68a551a661b4c43082e505be3c1474282b9043e0ab437681e684c341cc0174007831a12dc00385e9076e38941308085010e020c0448e631c523e147d18fa11dd603247cf84270f361e6480892df1d8e0b747cc818b04d5098635780070b7a4eb40e8848d12d24552003d3ad249a02d40e885e503b241bc92a80070bbe18dc1a894cf0cb5001e9d6818d249a02d405f81d12c6a41bc0ec9255096e5a2c2e0812f0096013c7318e291f323e2c7c28fad1d324a7c83a880b000e1c8c0a28eeb0faa3ea456e90d70a32158c7d5418da75a01140c68a43008a0984a9d8ffe84c3290c13080e72149098652189bd008a37e499b83cb1e0a09848a791a684c3290c31789bd008a09846fc9337079619fa533d179224d0f46220843707a1290e8aa89bd008a3ffc0548df9015e0014695838f070a25a42ee81d503a641443579131262126f602286af22aa0f041e684e7803e009427349a580b2034483880352d7525de7cb80c922b525969ba8f1291cb49845b648d181f220fa448ca4314e5217e6bd86ee83eb070405186390a92340c5b781f4903f471477a47fb8d9a5d1c9de4465837a3b0205dc62b07d6119405d902d1fe218743118c9b0fc11a2e05192ab02b60fac31c8ef92ea2188435286a70d321a7c1148e6b0d163844b6247878d323be20adc15b092239aa3c2c62d04be449404e8e74834b0694b38477fa4020dd49d0477d828243723b1c1f305523d02173c98505cd1d3ea89866e8d171544b1588d10a6d19f6b7992c722a906ce9d981b30cfa38ac44045938b2632a2325c63912fe383c4cd461ba3e2337a308c5d70f7e1a2a2c9c08f18ae0c1c5f9452989ee3e52290c47926c2206c3dc87cd2416148480f44dd8ab2207ca4b44d9947229d42258a66885310d48ab437193fe281c44d8a0286a713cc27789fc863b2e6c50081af17c10c6e35b876328f90c6628c8584836b382c22185b08127333466893f919a5023e907808f0c32186cafa8093020207cc3138671046208cc15b967928de0c74999833f02aa05ac20e89b5087210ec1f3843100aa4ad41cd81b506a60c647b28f6106363c1a1a9cefb1e963d2418dc5952b5d0c66177827106321fec3c0831706360614781431984e2192c32486f30bd23d4c78685ed1e6106d6923816712c905ae73481bd0189023e04982b72cf251bc18e8155011e) (ReplayFast.packedGroup 6 0x3ce370837101e5114e22996e107a5114e1e984ed0892280c5038a050d6a2cdc476903510ce11147ab43d387a6281c37095d901e50f4e5038a050d6a1b5c1e988210e2628144fa844914061f547b3894313f90f4e2298a07095a03cc2a48a0713f21af4aea956f08c24f3428a8a010aa615044ff8635261a0e3c87d83d28a8311245018a0727f218f44de44ad8dc2114e1fa8a05037627244ff4449895a281c2298541089203cc1b8851508d640d22a0c1cd0a071b840794453895a281c50281bb13fe073422980f2895b12b427aca0503764ac44ff44ad8a66144c25689fe88a7212c3708a05037627fc31781cd08a643ac59b44538dc228140dd89ff08a64ac44fb44538dc228140dd89ff20a607344fe862f0d5e212c2df915512be17841c2899713f503ce4fb89fd0de227e478c835308ee03cc27a89ff08a6244424e44538ce211dc35e837b13ea18c4a4294810c761ee4a4b84dd2bae270441988370f8a1f8c4df859b0842036422987b30e7e200227ac9f90c5e1794a40444f87ea2722079ca0309ea27dc4fc83530d7a1bc478c89fd0a0606ec50289cb23da280407987c3106226fca4b83a10c7617149f940f3a3da280423b87b90f9a417c4e0837d01e618ecb9a89d32c7d03cea4b84dd2bae20d441b844f01e61c4c3f186770b360a443a84503a9e627fa27ac9f713f20d4c37889fd13ea32fc3ee87b92b3e407c81989fe895b06ecb818a04889327fc0dd86e114090dc6a3f90890dcd0bae37886710b9e0bac4fe850306ea57541b88a0085d70bac4fd884b0aae4c1473e8a0085d7173c28386ad0de219c4240884b0a82470c256837506e228041db84e7070639e2146c1bb140a0bac53a41bb8f3606ec1468977140d0a3636a828d037718b4425844914064a0450390a3103606ec4fd91f308b227dc4fa88b106f652cc9848221291d06ee2248a032502281c85188191fba0a840dd863b1fc24c8c188909b13f906ee2e7844914064a0450390a310461f8c42591af240a46bc2229751054218b442591bd035203b4801919f13fa08a40dd91908893112450393791e7a280431d89cb0d6e52543af831a889313d442588450f36428c3168449067e023c4f8858d13f615544fa8689148227dc11a952a8b1b428c40c8fdd10361f342ab932327f24d7431d8a0105e25ca48c14555a14620647ee884b0d161634ae444498daa112227ac9fd0aaa1b5427a89f50b9e212402a8a0703c607cc35a922f127a0dec4fb45558aaa023c4f8830903ea27622aac6d509eb29d450384498f360a363b5966880c313d403090bb0aaa11f4224844f051a4a6a408d5d514010bae175881114fe496c19490c3137658d2408c5cf109227d44088a8e94ff173c53f884913e929fe53f8a8f9a8a276253fc661102129d64f9946512ef3c24b34479ba82a27cc4ec808f0f351dae50289f310c229d44fa897714024b049ae837b0aa627dc79b876a92ef08bc9f2863b12ed1dae50292c126ba0dd41bd96270ed627da53ac84b012a3f849ae89fb214618ec2ab88190dca46ec4fe8fdd14021a648a693c5140524463dc862729012126424884b25b121264ff83f5140a01540f1949526f228023f9d12114011f564fa8849108a208c3f187d513fa5cc42b4907d2a5e078459b47d58c764eb42a588ed140e57e43ea91670a1e24b4836804f219e4c423eac54b2bf2212c97a89f913ee46243888a012aee1fcc3ea48ed8c7618f450085bd2aa218a447685df13f224444fb49c9a9e627d247fc5bd26a2178498548f38042004476d45e1acce178243ad4770cfd211e2ba865f11fd07363578df5039a545a41ed06d219e4ec20e6c5bf0c5e1abc41e9475266e0734b9c483da75a18bc2df8623048e500241dc32106a91b3eb3289b48a13189c92e874089e31b4cb0a41e5a9ae2bc45b981e517dd07c64e481f089d70e6c7a144db876e1b3c275938321521a942454415a0d21b920f0c54f237d044e94e880e8177136c96784db267a02ec31486af2bd607845f18415067e2efc4798f3d25660ca48a986690aa627940898f6b1799105626d933d17f202ec35795ef0829136e05d87e5011e2cb220ac0bb0b7e18a420a8bd903c22efc5f1937112be414a013c5bf2d9607b40f7802707e200aa20ac54523fa02ea1d9c55304a502ee05d83b3173a2fac20a8bcd03c22efc278936110361ee4a2d8baf17b20c342908b04876710545e681e1177e0cfc1d98be301763c6c08940bb83c22efc20a8bcd09e22fac9b0881b0f72516c05d8bae876710545e681e1177e13c45f5936110361ee4a2d8baf0a9211840fa81c1256a2c142a98a7517b20ecc9d4441590762fc4a3e81e1177e553c5f584db17c607845df883b17e216dc40d87e915ce2ebc2a484610f9a1ee4284883d17b24cec23c83750c5610541ee851b0aa616b241dc4db17c62fac0f08bbf0daa0edc284883b03f2280c27f88570dba2ebc40d87b90f9a43fc43a483b83c22efc5018857175e070494a44db907607845df84fb17d62fc4a3e86891036208c5d787b90fc6136c08593e31c6e54d226dc84717d607845df8689175e2fc4a3e881b0f9a1ee427d808f17120c2458284db17f255cc43ac3cb17b1136e0f08bbf09f621d41ba933b0912136a423cbeb17e251f440d87cd0f7207845df8689175e13ec5ce8847061a2c1443a83752676)) (q (ReplayFast.packedGroup 6 0x16361c292a885b74eb40f781ed17ce428c40c8fdd0d5e238c16d8253006e154c865934d0c76596216dcbe7214620647ee881b0f9a043c4718bd305b64d349ae863b05e2476c72242dba75a07bc0f686d10b7a18dc35785531d7a4bb48a1957d05b634aa258c6d910323f745f188e317c212c45f393f90aa616fc9d681ed03de094c75e92ed1e0912c679e863b25660ca4357810f0d6e597c31b932f25022f8c915828706aa5434417819b0fc249f21b9cbe106e63cf431d85b70d6e4a0454f8be324560b9c108949486e72f84aa288210e2652540f186d50b1a0dd411a837301463f647578be286e7173c2b6425184a22bfc0478309021d094685188191fba206c3e687b90daa238c04785e50b8a1b9c5e982511ce60dcc5e395070c764e54ba884b086e71ac42408373219509461568b37079508d65f28ba904a22f9c851881b0f9a1a2c11a86f684a32ea42e788e306523cf49598055051a078c0f9949517c219ac42b82510b8119aea868355033619aa345cbe50d162f8496694948d172f945e386b90db220647ee8ba929120ab404793790c06043c5f3868b17a63af423e885b0df108d647182348def2f9437b82ac8dcf2f9485188210e26206c5f1868b055a1b9c5d486f7966e52ca373c3eb2e6a419cb15468b8c5a4cfa331c055299a07da301c08f0c991796047923f0c9917068b682ac8b1b4b045f24575876e1ac4a74856989023d3a1c1c3830d5515562df8629002e0e7452693112dbe48d4a7084f581860fca259c6270d5e16fc17b93090cf910168e7939e82e7404c57080ef27ea2574a67410f8c9a596c602810f080a311431786af2666312c1508cdf240e4a0431d8c4d1fc20c448de86ef02e6333c93e4405821e596c60293331896248cb6c91d519be481c940863b189a3f841889495237a311c0db8de4821f043c6258b83266613d2087cb8309ea15545c1854f1566043c8f291bf02164f84622410f8aaa2acc509854f092a2e0c48e8921124630c47ed881b0fd215a4085810f021a15d4622830f0eda07a458a85b50b7616e4b5293df0c5a0dd43848405260e0fd4739866300aa074c25945758a9e248c1c9967f260e4eb424391470c9915a62aa8ab30a9e1ac45c193e1188a4cbc3264555989215061568b8314262c3c08886dd0c9a206c41087b91cc21c4c99692ff06ea078c7ec80548a230444a34436d871e5014231836c8a0b1534afc4503970613d61858c0483cf18f4a8241c983ce3a5493b902f0d9a072445941e790ee1b3493b866703cd13663589176889f503c440409b8a26026c14688e9061e27b204dc44f011e026c23f9398889f11fc04d90c482bf5a347f540a1861e0a3204dc09b0a1e0a341838a13011e528a04dc4ed02be026c95886dd10361fa4146830701420a3418788e913cd02867be8a170616023c515409b89da1b740f193ad051a026c185830f060e28a44f3845f1429026e0f1828d03d202843b2828d061e2084389808f061627749b6809b050e5cc450f40a182be02842768a712576206c3f4844f14da16dcacc828c889f13b4050815f14e24aec43986710a1e275c5288a3909b255ec520415f89da113c35c86d710421c4c2e280a10ce2143c146815f061e27bc1838a1d237618ec33a856b09b1057e0af93791485113e050850514a60a34187937913c6073cb34434586160a320fdc2ed1109028635a84ed0dae20647ee8e3510461f8c37883450a1e1414227885d146621640508a490e2e20b42cd90250c860d0406c96fb014e1d540fd444f89da1ad436b88191fba0d14338956709ea1bc40508a350b8a1bc422786d1143e47ec18282b7141513d627686b50dae20647ee94ff0c8618ecab3855910361f34378850f0a0a16140308a590b8a13b435886d10c061b447d5860105960e8435584750f910d1628284ed08961ad436b90251042208c2ac87130fc6217442c9731068a41f2227c08f0a1e0cfc27a844f218913d60479376889f13b4282844f2db512b6183828c889f1b7422788731481113e36e88230fc61eb42ac8859148111264968867206a15d4832943c851b0a344ff844f06e30dc44ff828d851a03ca1b8c3711406212c0798de70c5e112425685c105da474c953887c895b03cc1b880b9140511260798371264e280a1b8c44906e22814079935913ea13d425689fd0896140c7bb83c922a9140e86f86291d9913d61b88a050ffe03ca224c1fd06e2112450244ad81e6114e360947e889303cc9ac93332cd21b04a308333056e0f4c17495ab27190f4ea638333056e461c9b981050ff50dc61b892b101e6212c5398a0125ea27dc4fc91890e210dc69588b3713ea27f422588450dba4eac2b48a4081e703cc27a82eb939603cc2248a03140e0dc41e989fd08a627fc175844509590f4e1b880f30892280c503850313ea112c17583d28a0703cc8a08371939603cc2248a03140e114c4ff83711e3247b43f943718892280c4e5845313fe0dc42228a0701e612b6288855323da2042229c53301e50dc6079837107a714cc4ff4371939603cc2248a03140e0dc450091ed1136589c78c83752dd10dc689080f381e627fc0dd8a050892280c50389cb06e2575450086bb0c7a1fac85786f713b21b8c43089f286e303cc4ff81bb140a140c50340f393961124501845313e60a441e98a0701e6281459b88ed2a09) (ReplayFast.packedGroup 6 0x1c17683290c19063636986af076e142469585bd280a55442738385072e17240c68007201e25a4aa982cb059e0b4c05480b323ee138c239906321291f260db83548f870744ba947c1863e0bf23ddc6ad0d822d5a3d9d0fd20d6492a3cdce03028e3aca3bfcae70d1e1e4a22dc5a708b51de61468777860e02823b5c5dd03e518460f4837b058e1ddc3bc87ed0c211da618789e88ecb0c1c61a43d187a25bb23a1d0fd2256097a336d3b32441198e225810e8c5f3ff4146461389ee08922efc303120d170e36694f9066653dca3081a12bbe1c022d4c5a92bf115d613c910489330664841447d83323ac222cc45901aa033c6f044599c1a03247254395861609421c1c30f04a10b3605880b70cce299a08ec5df0d5e123436985fb00561aa416640a180c24cccb34409b8d86447c98992fd23d60f0c9754061814228642908a1d143611642e1863b0c7a285c2e286d11412026c506806114223be48fd82b90cc5018604d8a0d0932283c29080611439026e0508a190a4228742e1863d142e171431d8459142a15d440d87cd0f7212645078a1b2da6282c77c963f14220f742af916280c3157c50d857510323f742908a1d20b60c440508a190b8618f450b85c50c8618ec3e0881b0f9a126450786b510a211f4030810f01360e0c08e83948707151c35886d107050e56457809b072a184c3a1411da9b6047492945c38c5e116450a857510421c4c0508a191436148450e86b5245e170c4ed95710ea918be0508a19143615d4410871308b2285433a84450a42287440c8fdd0932283ca838a1129fe043c1ba902b141622c43b48a0c8b87286c0508a190aea148450e88191fba12645079507142220843898677050e4d342a981e30f0911662ba88191fba206c3dc80a1143212645078521143a116450b95670a83250c08744598c5212645078a1b26024aa45068c1f19c1028624c8a0f0a42287450d857510323f7405081cd021e53fc84c863b062239141ee85c314223fd420540a18142282450a84590aea206c3dc8499141e286c49e8a0d2da607d4505445994120a843198a150aea20647ee8499141e148450e8a1b021e26bc5408a1108b247cc50588b11419028605089da893315d424c8a1514361abc2908a1d10a2150450c81cd0c5e043c2df92b122aa1784506838512be265c50845418aea208438985411416126450a8521143a19b40878f670c7618f4aa88a168cdb12644a18a148aeb148450e90a31435150624c94f31429126650d8521143a0a3418789db2146206c24c8a0b058a28342a786b11436148450e90a310421c4c428893d2382043c50c844b1ece540431d8575142d1266b348a1b0a422874146830f13b6428c40d9141014618e414687e9141a1d540f48f390932042ca1b917f021d148650d85210a8219b450a46db8a9615ba336c28d10a20c3cb3489db1e7a0ca48a98f6b13ca1d5433681e9292a285a2a0ca1b051a150440e87bb061e276c46a86db141a2c3c81992b68b6b0a44b9845418a82286494096688a83286c4038521051a53cc505830f2cd2276c79e8cd511aa18ec7b385408a430a342908a150b6a1b6e18795f713b516d650d89af021e148450a8a0f0d7244dc40d87b90db6283423b849d06ea206c3dc89c108ee2064146830f0582276c38786370b6a177a36dc521142a0a3418788d513b5148650d828d0a420a3418788e913b5148650786b9141a307c23b86db10361ee4b698a0b061e276c05186390a4250dc50881c9021d1d7e27795ba8eab0a3418389cd0616023c4e744e78026139a3a8d23d26a1170e35c91ee87270e4c2e14459a4fe116238bd2851d0117262e490e482a306240a8471181762fda083c19f020d1c1e93b882889931b2426446f7acf24082350c6a10e0d1a2eb48951a8c1b1aa48c345e58596548a1d7c5cb075d178e2e2860c8a13297c2f144b18a2a3fda22ecac7011e2ada1b9c033120649421a9c30b15850b6e28493ac84d70944183810e84a31a7c5f2835305b609441b98bde84a30b6c34f8be50b820d4c1288be311c6179c012920719be58d422e826b17ce428c40d87b922aa4ac497683750d150b6e1a982510bca2f8a128c69f046b2f9433883530b8257d42588be126f22f9c16d8bdf04a208d2258c3530b8217a435b837309622f7a34fd33306a51a2e1568bc726ea407a1a9d4350cd62ea434f82ad0d162f7c1bd835317c217142e0858517c62e5c8dd96cb0c760f7454f82910cee4e8440281e30f5256dc7bf46e7a39e22a234fc8e90b810f2e3dc87cd079519ae1a98be10cd618ec332858517c62e5c2e0943529e6028c441822f17be2a7c88881e305224fd43bf466b86a62f842e086e5286916162e0835317c233eca1a436d9d0a0db42f3801323a640dc3568fed0b7e455422a83c9258e091c8d3436d8dc20db498643538b821b9c5f1863306a619ac5f28be70b0a3f8431d94350b82238c15b822f2e7646ec9018bdf0d4a1a6434f949503c609740ac809d04451b9e2f483530cd62f94aa288191fba2f9c2c293c486a719ac5f3835317c62e5c54f88090b0b170418888a925c90d4e33585e90b825c2c3708bc70b8218cc5f382ad06a638742c28ebd1f563f4436f94351f562f4c5e385c1056e43a4188887b214109ae32f85e70bf209aa345c5c10fca50d2335c5c11e1250d22e0c603164d))) (q (q (ReplayFast.packedGroup 6 0xc1c44945958b2a193c04788bd0d3e1a9e18488928d3f206c3d4808100f657dc12891a529e6232a327c81b0b2a023c31483070f521abca7995eb121246b4087459591ce0c1c047892882db23143d5859512c601fc32788191fba1a7c4b5887311520c447f093c502d91a7e78488728c9f01fc03c86dd21461b64276896b0d72252c36d88e912ae13ec4a24595918a16542a580790c4e0c3c44e91771cda1a64a688873136a5d3c8da8097239d16564ab807f0b2a256c04f889d118a0c1c48282b7244e09848da896b12a20c442ab935c8b2b231418389050fca1eaa296c22f0c5a480c8da852d06224a24310448f89de52020b6caaf0a4501fe03f816d11f10bd642984be82db123c03f830b12cd01fe247884500fd041e08882ac80ff01fc083830d0f56224a083c07f0f56231203fc64f109a1a9c0b686ad0f4e01fc3609539227a08bc42482f51f1d01fe3d387850d4e05b4356807b00fe1b8c425822f1f1e396c08385950d8e44f22cac16d00f638fc03f843125c639640be8e490b2a153c156886302221a7a425c16d0d4e1e9c424cf7f0fca5abc30a92988dc701f403d807f255a1b8a3d3c16d00f6020403f822f1cad1e16353816d1efe17343f291928dc708bc72146a784c2193a12dc25d04b64884824416d82da193e9ce88c50a070c1445e424d92520c1c473416d849a05b404b809d00f20cde901822f057e0bfc19b844e849b05b413e824d109624ea126c24d0c663874b85850310c21f6c43388730aae0c144879709109d09360b680a3049a193c3538503010201ec43087a710b51a9e0b68097013a1a9c4ab830b0d3d1a9e03c807d00fe480c31691df045e1a9c15f84091a0a3b8c17f8e0111de3b7c2ca8ee48c9f212413ec2b7240509360b688710146151443b824d12c60984371424d814601f403f826110e609343278ee31dda092c124827d2d0e1e12327c44b0c9d0936051824d089625cc1898908849b1ab403e807f1dc609349844877881253ac8894873920a0c1c462487184c2140a42dd1a510b52186430886792a20c1448c48618f9601f404091e9285d21762f196ca90b7193c49f485986162402281c957060a140a424c9630dc70c14498464f860a24220b6c16d2c3d123e24786e30c9d211638a87d08c9f123c03c8845109223e4af786990c9e5d54428c62d045e2c42422c8f9091e0c1c49a88452bde1a748da448fa66621c424788512666268447c885b10b225f242dc11109fa413242cd33311f223a44224851a66626ca247d333091d212e1838900891f23e403c884b091e057418788b7045e117c9018f8f009625ea3e0c15d0a8a01e403e808100f601fc37794550d3a36146c58d6508761f0430c80e101c61a0a425c64f11f1212647c8845861e22da327c3071269180e0d78d888ad349fc41444878d4a121c24184850b9a1d64739802a87330c1c5c8438d860e2e4a1c3c1af05190e0e3448250848318b41308c610aae257c35395be835715143c28ce504a5056ea5e8af6823318b40fc409f8052027c11b8119011e2c2a08cc09f2c8e00a6014811900aa08dc2e781f2823300a418781ab046e023c301811906122e042ab8237112a153485188230fc6206c3e686b11c1218ac8e093a928122e1c8a0838d1a4a54ac23a9584823306ac2a6809f1fd2056a014c30d00520c241878b78805306ac04f80190482046401485688233090404f801903560e0c08c81171f4d0e0e0d590c70483027c0d5801904820c3c75e935d06224ba411b81ab061e094404f801904820534a9b91a329510906241848f02ba3864799897a8357027c1208237294a09040d5830f04a208dc1869537226a51ca120c1ab046e0cfc120830f0b820c240478e9d226a2dfa0d5c383046e06ac047830f0c063a743449554870708dc0d5808f07060c3c85186031036208c1848e9d112a13ec3e6905f0fc60dd4315838721022e021c1c1ab0483023c04f8237161506ae186809f061e094411b8ba11722428c0d5865b16ba0adc76e41ab964e51cc3449498813f0c3c1c188490dba208c3f188210e26211437882370daa0c3446288c1013e52643448b910d62153c8e087111ece41f43d6973124ce099c73f81ab035a090439a94950c9d027e18688c7046e196c36e88230fc6208438986d50d9a489c19994f729f21c4411981590e9e11141cc809f184651ca3a7c6752b62166204fc5510c5659d420d809f0e9d212641a8382908b0e0c1878845106a1b72422c6d5061e4a043888f3d0c762084389957126f22114a4a8aa2908b3cf431d830f0daa4a0438888210e26090433b48358a020a32419c4612e2920be3e4816a864b0c9484b4829810e022405a80b71ab120762e681f6902321b487a47f380221fca403d70700a9200686a825e8bbf008400f85de8b9b00a42e647f3804229543cd45cd8c5a17343f947ff810e187a3f9c22d0c3d1f56a6581f68f371bb40fb94288e9f02246ae461f8c3e5c9c31145dfaa3e00aa256c4ad00c1138e67e8e130f35001e003832909c5001e00384e389c64f2418188bf0616177a003c4e3016e02d405980a91e7a001c3a7927f099349ac9d640078d5e34ac0c6800705961322271c4e322a9183618382c71d3a0444030448b872e0e144c286af076e16f42e4848a89c724349d68397070a261436986af0bba176c2fd86ab03a2) (ReplayFast.packedGroup 6 0x295472285e11bfa00dc27444498b7a5a140028e290b92501435786d10c5229548aa903f0bc2163410f8dfd12d21154082962107e6187c7638e992802434409b82371016398a106c20d0c090e4e9e7820e823f1e1c08f438786f607a430886910d26175ca088792866b4f442c941fb8de201c20cfc19f03424ef20dcd41f17a901c611f807103f64a040dc41fb837207ec5ec899d061e04045b042db811e07ee5ec81f5860e30fa0e1c65305b506fea158b80837306e4a159424837306fc0e181b8837f489ca8541b9a95e12fc6478bd880e308fc0df81f503f61f940dc8071285507ee11f84b1037e07d403881b9044e50ac2a584d90a964a4436581fa845702bc0588982844f01c40dc941f00e206e41c98335044e0c2c601422783860c2c630868911d231b20e1d4f7044e08aca7c82b7066654840e1433580e252840dc4071837212c41c3844900e20c1c61d810f156214840f48501066a4de461e407188920e1c0dc8393021e4eb40f18915067e2354a798c21182613ec36e807114821acc08892fe88930e1c0dc830712364c0a1c3c3232a4204020fac1bf047e06e4258838703e90e4e18381b8870f268c0808dfe83eb08fc25895b8838757340ac864a837f08fc0df830f037106fe11f81bf297206e20dfc23f0372023c183830f162506e62588bdb153a070c5ca829103722e9c0df82510baa48ac4aa863b088a2e9c5ed88dd0a964bd4176828d03ea2edc42b8bd52bf252a20facbc5051a13e446e850f0ece3e242d9857312921d320dfcb95089655eca5484fb11d22eda0dcc1c317b606e40df86dd226e13ec5e29141176d06fe5ca8a9d070e20943c588210e262e541488347060a52a41888b8113be19da0dccbdb153a070c5ca829111ba19ac2ea86d9104a1e2c0fa81a9037206fc1a3830529520c445868b8083eb070c33584610ce220cc28790b1270207e20e1cbdb03860a341c98a5d0db2206c3f494f303ea4de4694439384a2140436e882110461c4c3f1839308921b3495983290aa61d3c2cd8445035242c2224cafd013e53cc5ea43938d6215347fd8afd013e44645ea41c397b62e9c14681c304a2140436e882110461c4c3f186cd00cd070e5ed8523051a01540f188dd210a151c2878bc5038612d427c8bd7066a2f548b3839321820fdc22445238a460a32038c8230fc6208438980708a472edc5d38bdb153a13fc5ed86dd10461f8c410871311ba1b3479e80670c7608d42ea94e526062bf2258c4b10a464ccc5ca4523867e52a4784943a8a1739bc3b144b18616148caea851520aa12c44a983071806179428583f68a471b8499983070b86300a11fcbdd19260c1c0478c42847708ec11f82431b5908ee6cc823b1b35140e91086b11f3912b60cb8de287cf4384910432791e64fba190ce1f1c5a17b471e430998e231e48f68c72849b5104185808f18d9091621a953282ef0c840aa883b02ee05e445d924305fd06ce2a592910add0406191858f045e261cb57809705fe0684a074095845e424a040c5bf054226d47de861b064e20ba03fc28d0eee0d140478a2e80fb154431594f325462104a6881b280f70f2c7b787dd23b1009e080830d00fe009c40d86d90d6e148c35c86dd214601ec45c88a5220e22ac280884280f701fc013881b0db21ae403d8f0900fa244c18388d680fb01ec03f802710361b6435b85230dba441c327825109f601f203dc07f004e206c03d810080fb23a4469407ba1462162013c4ad11d2009a03cc62b07ce2ee430e40278d3e009c03d87cd020201f41228079012a193c126407d810201f43e6919b12de232c183826112110936281810080f704041848101061a227c449808100fa1f342d0402780f612b4040807d0f9a1a7c8cd8027275a2654130824c804f0fd4080830b0f9a040403c88e70b2a0c1401388bc86130c34450407b8f5201ec3e68101060a243c1848101061a0984450469f82020c2c469464f86160402256c101061a0c2c449430982020916185859482db07a422e410180fe040436c807f02da1ad435b8523048a4de44804245860e05b403f86b70a461ad40479379127504060b6881b095a040435382450d3e47cc184864e8d3f1a7c047944b00fe4a0431387a926121a6c34c807b0d820c1c49d8a5712111b0603f890114ae232a03dc08100f6482234fc24d0e2a1f02122c81b048a023c34f42458d62206c3e6807d0102189c04792811f86091448c893b23d2043a34fc7cd00fa02042ca86c1060e1a7a360c7cd121e0c1c2ca46a780fe1b540478931060e1c42080c1010d4e206a122c81b060e094412287cd00fa020448091e92612236a353c6c10db60c1c35346db91320c3c45e46c18c6e1f3403e808122da45142ca8307121e1a7e8cd89188b2b01f404085948b430c1c8cd889916ba229a2cac8d32336236a256c16d095a0c26187808f061222f2256c16d0c9e023c40d85950c5a12b48b6830700fe1f343d4807d010201ec487919b1232151434f810f234a13ec2d089088d3f0c1c040807d0f9a466c48c807f2bde072434d86991276295c1628908895b206c2ca807f0f9a01f404088e911a6466c46d869f2bde072434d86991202295c465885709591a7e040807d0f9a234c8cd88db0a8a1ea403f807b04a2469427d88cb0b43417c05183eb06ea1682256c07f0daa12b2327c08f1132)) (q (ReplayFast.packedGroup 6 0x2f2c183808f18690586185811d891631d41738c5d04b631dc00288210e2656340f38c73023a0ab47b3863b17220c1c3728bfe823b0474635848b18ea096c63b800510421c4cac681e718e6251c1848c792e663c24383934b02c10c265c8958d061231b413096528613096c63b800510323f74a83830927b504765c8848b18ea096c63b800510421c4c4a0830727b614fc63c83092a0a19d47f093c704ca036c211819302390c26ac681e7155e31ca173c2e729e631c2173cb9104b631dc002881b0fd256341838bff01460b9c1ba85d903c63dfa173c48b18ea096c63b800510421c4cac681e718e648042228aaf0ce9096eac681e718e6575424582e7280a0e645ff86390aa2028c441822f2766096a173cc5d091631d40f38c732baa0ab4225958d223e1b842768c6b067631e477484dc83cf51cc0f384c718e109a606d842304d1047608e831683cf079c63c8b91061e2c84784965283cf122c63a85cf0bd21bc417381e706122af2173c48b18ea1aec31e92410fd62af20f3c48b18ea18f40f382e70ce9079e2458c750c7a079c33b82e7900a1fa45c894631579079e21181931282099406d82690f060e6418b40438c7a1bc42db804305ce50240f394951fc2208492887f90e261d6c9b295010842036c25f448b957a135c63884c90915135ea3984c78fca4f6a245d473091631cc26b8c770d5a16dc26382ad1722174c3f38fdd060e2ffc15b922711524d6c63c83110d760d842968c6c89af122ca4a8c72898f131c55e44c983d22e42263c4c718ee0734638848b18e651145c844c7a8e618cc3e8448b9722595467d947086773fe49ed43318e0640149ab432f867617e43fd401990ea1a02005d5c7011e007436a81f906660064197833125fa194490f91f107de1a14b66903900150d06836919709250b665a89026803b4c0400e85bd275a0b643688341056e4854836919709261abca008e8d262d0d061838c1f000a206c3ba81e3060e1ee436a860d00c21a4ca5a8e9c803b1b4431b87510b7a16349d681ed08e217ac16c8307003a1abc36a8a550fca432c7828037200e0b5c0308c1f1d4e237c2d4851685b34c04a0282d9222a0b644a186d101764de41ab83410817572c5bd43578cc218a42de82b706661a8490a434184a24dd400288230fc62084389806685b318a44a1825126ea4eb42de86af0da2001440d87b906ae0d0405d85e125fa4c4c68089c3250a102c0e982d908a90d0641187e310323f74245909927ae15643d68341226a2e8a245cba52806549a1abcbd12e862f0c0d9d403203d00160d986d90d72001402186b717964de40c641b38086001436c86b9061e0d5c9bc830b060e06ca1abc30f0086001436c86b70d722d54784876483672c8c7848c00831b2e4ca9b83051e122dfa021c6dd214600148b490a3000a1b74684800521461b6435c8bd1061e24f45ac40058db21adc851800511d2010c84292bd000a010c98d908511d21204851960d025e1ac47678b0a8087001447490a3008606cc0c6820d0b7a5374326418d8086001447486dd214614040c689ef013e29b20c6c1b30dba13b40c641b380861b7436c86b721461532021c043000a23a4003914107c9010e003800511d2010c36a81f8800b1b740028d0706ae1b7427681b288e307bc9d64357a146001436e835709fe50821abd0a31786428c002941c82d7122c954411d8f0609a2002c0050db21adc36e90a30daa29dc6718329166e3dac1878b69060e2c3c15b86f6800b1b7427686d90d6e1acc8518cd5000a39c41db816b06ae16f428493ad072e13242e485dd02390d5e36e800509da0f94230903482d71b742768356800b335436c86b70dba428c7388ed721461b6435b8cd50dba39c436e84ed0db21acc316903f23961994002854b00aa45dc2639611252900168e586650b8a55341db85c9000a554c4c688b300a615c409884da808705ac02186d90dba428c31384711f861adc7384471a43e010a0b5c04308e21b72021c6dd0db21adc26b84e700860ca48a9865f0e763b2c0b58501106a1b6435b86dd0daa29bc474876882d726b40b5404389ce151c36e84ed0db21adc85180430a99139e26b86d90d6e1ae48519281011e344491f8f8289af135c27386d922a2489c31386b72b66302498c44e78dba135c8518d0889af135c36c86b70dba428c273854d9a76140453844e78dba13b426b818d0a8e23a436e84ed0db21adc851804316ee027c6a3420d9a6a027c5b5404389021ac481883b70e66172410684e70262010c05b926f0b15010e24091f100863efcada45478dba428c66144d78a8e11fc36e84ed0db21adc26b830b1639135e32c9063257e0edcad284d705ba5bf22a3c47f14421b72238c6cd22ca13b4329862722a2348443c84711292152c8774027804e23c2297c0271349148e01389328a43009c384443f804e10fa287c0272e25104e013841289f3009c8a444d9804e225a25fc027248912d6013870c8963009c39b40a7804e029a224c0270f41110e013873084d3009c39a400d804e00320e5c0270edd035622186fd2d99007600e844927590076013801d0b7a1abc36885e907620edc2fe8f6d2c9a01743148a55275a4c0497385e10ea2451c6fe90cf1f4a38a447f94011f0a0354297853504d2072c7d5882b1dd500769d2801d076216f4a0286af0c52) (q (ReplayFast.packedGroup 6 0x1ab40b6871082631fa434c86b70d62019c37586ad02621c441878b3b103e2d8485389ea82631ac403386af0c7a07947be4077810e022431140298d324a1401440759c2a1872014c02901ce01d403b83cf1f6101de03a802901ce01dc34b869d0d5a1a6c80583c509c237b446c88c92c2901d606080bf00521bac358901921fa01d2014c0290d5a534437586af03e650646ad82ed03e23b0c09880eb01de364c101c13b028e06bc6bf8dc50ada13442d841318d321ba4b3682a680531a641528029250a2192014c6ad0d5e53440f9829d00ee19c437586970d3a1ac4014807f0736355c6cb8d9d00b2491c1a48d8f05d2367c0a3813104da368c26892911b4a104c8f88dd48053534435781f31b4e534435786b103ca08c401482c3292100a611880770d2e1a746b1820305c23db41a680288407534414e8077248e36ac014d4d10d5e07c427f83e5067e084c12793c71fbe154c0c9826d0406119c3ae80290f0221a453c424f8c76118c76442319ac6534435781f10d622d1c27f86b503e601dc34b869d04620d2417481312be21abca6883e5111a2a8446490a725a22b92118c6af0d2e1a7417082e51eda371418884d304263f846e085ed15d901de03b925504ea1ac41078015004a046ca6882750d5e371c6d382d3248e237c0f8407780ee4e2a113c2292cda444203dc4fd0aae01ea100c097013a22a415b91cf24065d540ac820080fb08bc03e41db88f2155c80d90b4838721442e29754819b03341218294831b001c36a8f09244e07e20a1c78f116a4dca04cc08701124562041c083012e027419b815902aa113a03cc26105e9019e0a1806700f2489c42981c3000e08aa03cc067244e076a033c0070daa019c78481f929ee08c44458f0929f20adc19980070daa1b3435785bf03be01e49d68357249a13c41a040798c5216fc35794f7046653e40ac82b72b9a0c0c36685510712384403c80c5013254f468f406780ce53cc00393db00ce1b54003824f0e22196c0a1825109f618ac002881b000e028c1e591d7044e5b740c6424f80ce050c003862b049e078c183810f09f600144108713180e196c9678d1327d9093e002881b0fd20e64603865b0ba6028ca1f4067800e0724127800702860e6427d86cd000a208c3f188210e26001c03392ce849f001c9ed422b84d6301c9ed86890393102c1858bfc8287050c0e4854b25210726784902f039208ac43c414382860724002881b0f9a076c29f833328c253e42a9814d049e09e4155851d208e11e466c42ab83b614fc19994f928c2154c0e4800510361f340a6824f04f2050ca8542798d9a1c0431d814d000a2084389881b0f9a0724003830d0cee12f428e8ac0849f1bc403894c50a39076e003865a828712ac0a183031129050e32f902f0d9a45942a581c9131224ac0628847244e495c07081d4824716dcb7f40b999663302055c307184d004600886c90cc21c041a581bd0d92198438083231b7202ac3128fc08023004499980b90652001c1a88dc702461b348bb87f31e75048e0f984ea81733cf433380b92566116c33486672566066c497834f0022050c09181f324c22c5c9d990fb0c5a2004015805307b5050e33486672566066c49786cd069e004409181f324c22c5c9d990fb0c5a2004015805307aa133c7aa4123a566066c1a78123037a503a008c1bd1e7a06dca894007828600440038a552605035660883071745001e79e832922a600440a18a550cd2001c7b589e4800f050c00885bf000e4eb419486cd01aa40141aa82471bde3dca003d2b306521b3400881430d5e03542828007003a161c802932501660d540ed930d048e17e42b39146800f001c0084143802253cc047827919aa035436680110d5e4eb415591950286093a155c01122a6023c9d680d50aaa20f213cc0d500224eb40479449049f41b498841d582f24b240be41a19a320f2c15640b5aa2a1c0a054cc17060e2eaa010d3b300a9004606a86cd22a60ca49598f3d002249d40e0909b011e40bc38282791a3607541f24011815202d40d0802100221e6c94841a1816a4acc0d081b71e7a06f43f092810152454c06a89a9254601542398b172256534c1ed901507a9068605a80a91e7a4acc19491530d9a035440b835504f227947b581a1210e01549d99221049e0cc205ac0a9000a208c3f192b30aa63cf419491530d9a03541f2808f0aa209ac94880b506aa09e432981d58aa24bcc0ea8917013242b471340b58daa06a459f859a81533cf419486cd01aa45b405488e907ca183c31880b52282401205acf3d0652205c1aa92f31c0a0384ac740a9a2da3cf4194956506a202a405a92610cf6201c155427984f257b208fc367083103562a292b30afe15f408f80d50c5a49a4b68940f13721c0206ad2b301aa131c1f2411fa5660354263811f0c5a0f9208fd2b3037a131c06a811f06aa1bf42a2857903924c2434c861d27763f1c1f2411f853e0f9206ac5450afe15f42bc81c9023e0fac31590e30cd203547b480c52a1a026458344c9837a02b494b862d1a36025c40081aa898f1abcab0448ba5ba0d82211c2f70cf90db696181cd0102547c363836c86e30c1c1b84399a8620942040d27f01010cee97f811101410c26a7993ad03da1b7441088230e261f8c5f88bad2e62499c3d682870352154c0d542e785ce32041858bca85cf) (ReplayFast.packedGroup 6 0x104438d8d6f0e4a0242004cd63006600046de821704ca36540c28009084e374420688151add00266b180011b7a034c26c4003815a000437586af0d621ba400183c32cfa358c6de8dd9006a034c004885f268236ac10a82632d7a1c843b9922107ce03e411b8d83052a04fc1a2400980060f0c6ec8221096e358c0a2967d09361ab435886e92b3a17d403f828d08da019c18795e706160c1c1d7811d183e025489440039b8e1bac3748d6307ae372c6e7803506b6004c42f80091b060b4c00140cba33e07ca001c0011b7a034c6e786990d2e181c6d582150006377c065912f1b61032e21b86ad0d625bb425680671b2a050403f4013800236f406986af0d624d041f38dab244208dcb5e80f10e364d243928db1011a092c6b74009800236f40698dcf026e386c38c873d001237742d189d5096e004a058c6af0d620d8c203839e815b014c00086af0d621ba40f98b17230a0e7c2088800815700d40198da080eb36c411e8da6800328dc000405d95aa33ba020c6af0d5a1ac44b280410b3a07a456a8d0c805343f492540138d5a1ac40eb40018d5a00048668dc68003371c02e80290d5a000434b869d05da0d246ca80131b060ba406590e70ef2037487440138d5a0bb41a48dc900021bac35786e905a604cc00d8dab00264ecc42f826d2032369c6b180d10ef9017602e80ab00ea365405586eb0d6205dc0569583033a360c0658778815b365405586af00424ecc0a9812d210e369c6c180cb03e101d606080bf0d2e1a74056405d8d2e1a7402e80bf018202ac03a80ad869e0d3488182e280eb0174356807f0dd61ac46ca80cb1b060674096958280bb1ab401480010dd61abc056839b29a2017406282af0162454c0b680751bba04bc2d88cfe81bb00a400086eb0d5a1ac41da949f086e06d470b40ad8052033ca68805d055e02b4058c34f1b8d02b637586b10dd2369c0818d1e80531ab400086eb0d5e1ac405780ad0162039c07580ef01c2253c24b829f0052071c03f839b1b1e355c06e8141003635ca0e3c6eb0d5e1ba402a868b1b4e07c437586e91ac636546ec81410276217c4688d8280eb030405880c30d321ba4705807482db1a64374897482630304058921a825f1a6434b869d0d360fbc66b41298f3e12c2014c6af24c2346c0f94001800200a434c954c81bb1abc3588141027635c43368d7c800307f4000833f096e0a1c3568dc706920d3c1698dc91b2a360c0c280cb00fe1d5409480050e7e20843a9876121160872065c6eb0dd204ec09a8d63202e217a000c001015741ec57040018d2e1a74356800104ee09d4b0a400180025344b329477207259bcb5886af03e61bac35682ed1ab650646c98ec3040607c2000d10f00521abc35681f927ea3f4c9d182370bd212dc35686b1076e0bb46ad8d6d1b26370c6e0842122ea00041d68dbf1afe1e5c09787252c4a4bdc6bb405d8d321ba4b3640398d5e1ac44c7809f1be500a624b8dc7069e36541a48dc9030a1ab4055859300521a6437480cf046e0a6406e80c11ed616248b996ef1bbe07648b882311b5635bc6d3805d0bda00e40658dcf06d204c431f86451aa104c613880c1096e1d5c25883f50fb20fcc28c857b0ac6377206ec4970156033c14c8dc7069e0d240148a370dd61a6434b869d0dd2346c05a9173236a34b48b881d4819f1abc35684cc815712dc01480cf146e037405586990dd259b46f840ab8d321ac403386e92cda45cc04f8131177a2d2411780aa8263001440d86ad0d62019c37586990dd204c43888d4f1a6e0b144af8ccb103e349a098c00510421c4c35880670d321ba4b369173050e19e40988ce3088a1bac37493ed06ea45c420d4131800a206c3dc87e9013e1ac403388cd0d6a04c443782210efd04c65d68b39060e08bc60c40dd8052033c3588067050e1abc34c86e90d36351c6758d43000a208438980dd1a5e257cb988d231dea331206ec0cf0d5e1ac40338d470d6a33ac5f48a69060e429c62795db1a45033e06e86990d62019c01486e92cda45cc51b86af026218646ef816d03b236ac13785ed1b9e033c0778e152cfa0f0c1e2843302fe37646b18d950a5e18fc3228d4a819f18646ef85ed1b9e09bc6ea83690dd61ba48b88d6f019e08c46d381c71ac65ac41e383c126a6106c67a42318d5e46720e3c1c7042641dc88d416d887210ec9c18dcf0bda36ac1698dc682631abc35880670052037435b86990dd259b425b82870d2e1a6c6b096ef1ba2187420e863b21e211046ea8dcf09c20d7c27681310dae1e5c40d88210f461ee438983e3083e42d467640dd8d321ac403380290dd259b48b984b701ba377c878866f088210f46ea841d1b9e37441af81310f2e1e8c1f083f922e235ba098c88f1b9d03762db86b70d321ac403380290dd259b48b98a37096e0a1c375813128fa206c41087e90e2603740b6863d12aa20e45e18cbd088a0dd4187841b04922d3a0b6c6b10d5a1c441878b4b048e05b46d340dd8d623fac0f18df1013e0ab4b9880dd277e117c5a541318dd21a6431d861d0d6e1bac35786b102620fd4437837b0442372c42f8363278504c6098881b000904c637486990c76187435b86b100ce59b48b982870dd61fa409882370492091c6b78da7007207646d5805d04de17b46e7843902da18f44aa8839088a4e6c1ba817f08365ac4af88ace82db))))) (q (q (q (ReplayFast.packedGroup 6 0x298cb38406f8062000c017846f086a1a640d389590e2d010600180010dd21a0400180410ca20762020c0310c76154c00086e900ea09646d386af0d5a1ac41cd8067008101762bd8c2e80834f1c0f240319b8e358c01780030082377400086e90d020f241e186ad0d625bd425b938305a201746da8db71b660d6c2158193074e1e5c3cc87470062034403b8d91095a05bc0b28dad1aea361c179911c80630164169803080bb01640698dcf0856372c6e4913f032609940944041800600bc34d869700ba13846ec846b07ae02b40208da680bb00bc001806f010e59f418886970d36139400086e90d0218ec231846b0d5e1ab43588dd91bba360c02e80b909760dec66d80671fc233a2043cdc9005e59f4001802f1ac601bc6ee81930d2e1c0c34d84e508c611ac02c80010d5e1ab435880351bb2360c6de84bb027e017405c80d304ca0dec86d8cdd055a1c642ad844880df37740178d6300de000c00086e9005e1a04235846f1ac619c437586b11b2a36f40cb84ad038a4a446d8833f14960a5c6d5406facfa04546ec40318002064c25f844304ca36a2017c00300024732012c111021a1482001c025000600046b18dbd1baa36ac10a845d0ce6377c01886191ba201bc35781f321a208dc6b7802f217a1ec2018c6af000236f410a89e10dd61ac43748db1010e44bc018866d10bd021e0008dbd00df0dcc6d340258006000435786ad0dd207f401281d91ac636f46ea806f00ea369c12c821707362a345458a890ce60c6a03ac0010d5e1ba40e880ca80df1abc11b81f300e900966b18025010e01bc00186ad0d5e07e40f985e90d62527c31d8dd51b9e033c6d3842100ce015410b803303ca0fd491294ff0f49009603780030d5e17f46b18dd51bbe0164339845d042e371c6d380250f860b3c1698dcb1ade37240488d82810f358c0438dce81230ff40c784f8810f01bc2f4800300021ba46ea83d5004a097c6d3840d0066021c6e890ed0e5901be0008dbc807f063c221402580a6582a009c08f03f10026000823b1ad6359c11c8d688007000c000800900260f0c1e4803f1b96358c6de8da71b9e021c38c8795004a12dc1d5913f0bd210ac2168ddd0b2e377a012c0131ac6000c1e4803f000236f46d380870e321e5400486ad0d6200942d18516804b0f0c6e783c91b960d6c37586ad0d621ba46ee842b07520e9c2608d830346006c42f8025050a56744598516804b0b74a8740138d321ba40098dd91ac60024001802500dd021e10b82b280df00046de8da7042e034c01980730e321c6c39e907f0e4a08146d581030502369c0008dbd00de038c8868d6e80df021c214915f12c23a5c6ee8d8309c604946c640259ac6002400180010dd61ba42f4806f077a59f46de8da7007e085c06980730e361e440128ea50776374400b83590122217c24d837f07ea0fec6b780e320ca3f344ac825881231ac4a0b4025800601bc1de803f1ac6369c0008dbd042e034c039871b0e4a17a400486eb0dd212dc110885f0122012401240919b4e00046de86af0d5a1ba412f8d6f03f20e6c1f283f50121009601283731b55009634d965d004a44b2037cd630006000437586e91b7a369c1eb8dcf042e034c019806f096e08848c5885f1ba20144058406f87ae000c6d385e900120004375869700821184880965d064e543c89985970b5d004e21884370c3900266b18009002617a400086990d2e01bc1e183c90c0e373ca4f8dcb1b7a0a0c1ad821701a6446c38c87210f2a1dcc1d48f9f085637446ee808911ee03346ca406f8006369a004c0031b4e358c0378dcf0066004c03785e900021a6434b80c91b7a3724303949f042e034c1328009050601cc05580ed0e3237743ca8d1d1f3e3742064c06f07ad02ae0c980e680df004c0018d631b4e3764b3e83b70082369c01980011b7a034c10b80730e361c946e486eb0dd20324055885f028a01bc88680f51b2a35bc0b28d8c815702ac2d3917d1bba12ec6c140ab806600046de821701563722064cda7006600046de82171b921bac374822110be03240b780ab81563652064cda7000236f435786b10dd2097c6b78243012254445a04013800603246b18da70066372400985ab1b2a0f0c06e40138026000c34b87031bba37240c98d631b4e00cc0008dbd042e099406980e71b9e0ef407083d10207086c6d840e788561362064c69700261c0c00180c915a243c4070c0011ac636f46d38dc91bba377c0698217006609940c9842f09b1032634c869700261c0c22b86e92dde10241fa80030002358c6de8da71ade085c679809080ef000406980c91ad5004e34c86e900ee10d42a980030002004c01f8dcb1ac636f46d38dc901a6085c13280e101da169c23983f500e61c6438d871d0f2a1e343928791012235bc2048dd106ba0dfc07384ed0786373c92c94071f3e0f7c0c7818b0d7e53c2073c6eb0dd2376424d816f10bd03860008dbd1ac6000c6d3821701a63724009803f0d5e1ab46ca835500e61c843b99117046e07e2066c0011b7a37241a182650d3a1c2c88b80cd1b6208dc6b7827b116a038c12282fc81bb06140008dbd04ca085c0698dcf00e61364390842d084e1dcc6ef8dd10e1618646d840ab828e01ba01fc0ab1abe00fc6ab4013877a000c0008d631b7a369c6e48dcf01a6085c019800911ee169c568807307ea) (ReplayFast.packedGroup 6 0x322c601811d191201f4344824080630094037802f00624a1c03e8003037d01d618895c8806301bc017805b000a206c01880751702304c1628c2080eb0094943863300b6001440c8fdd0d6a08bc10088a904ba0c440f1815e80df0c1c0019422805f000402d800510323f74378802529e6073452a93ad23a63a140f787e500de00bc5c093451a1e16fc5358ebc805f000ca1540258006009401781b880630c2c5ea402f805e1f94018806f80064df2018c30506162e02017c003164a0c340019596804b000c2e781f9004a078c02d8003110600bc4748067047e016c02181e3000a2084389881b000600c40f48b9517ae49ec182803d845e2e02018ca9d15960b14569402f88ba07a45ec40258b9e016c00288210e261d8440d87e9000607e43168025005e2e545eb8a9d17b21b442e282912b3619e410c863b0bb211140fe861d0c160dd490084e8805f000c2e781f90c5a016c00288191fba206c3f4942b0ba6063411788a9118608fa012d49500b5000e02d8007047e00bc001804305b6000499c802f000616dc02d8007047e1ad448f80548007000401280030062023c01e8551238207d201ec05b005e023c002881b0b9e015440e81e31ce63ce4183955c80630004001805b005e2f6423f8bb70376215c4518ba6804b0004001805b005e173c1f285512382542a001c003011e01da001c031004a000402d802f0b9e023c1f2862b2bd6027caac8002804b023c01288dd060e246a012c08f004a0004368862d2bde1714474800100b600bc11a800510421c4c2e78007047e0cfc5db868909f644d49f68ba7178a0dd42a880a328723f64246847511ca0292012c00100b600bc002881b0fd2001c11f86b503d241643b68307245e1a3c2dd85b9122a18b4af7810f004a093416294391825009601e837502164c1c050848707ea0092018cbd7060e023c61e402f810e00bc0478b80805f0c3c037805b275a01d48368087128618a4003823f0d6a2d6c58984b316c21b644108713005e54040568b5f09f65a9c5a1402f92862d6c3148a55088a112c59a838f1c564174018802e815b016c35a955f0cea0b648468b5e810f021c03740aba0da02462df86290c3e0bdc91a84f504ad021e183909100eb01d402d94f30c6e001c11f87e51286428c4108713010e0c1c609810f1ece549c31e8375255230f2043c8210e2618dca79823f04a22e9c22595272a020dd49548bd680ef2a741838ab080eb02045ec87e503e901be037808f187501be1838bd480bb035c0e5405b97b60c1c620808f2835011e2778224808316fc314913b0c3e0d8c1f68017107a5b7a01cc5bf084500c622b8f24805f0c7c32b40298c7618f419a400980023f9a001cafd013e2f52000c02900061bac35886e90f66000425b822110bd000637480030dd61ac43d9802f0012000434180290d5e1ab44a785f501ca1d0c0e081f8805f00bc01480030dd61ba41e28dcf1b0653b442f402f8052002400180010dd61abc35686b10dd21a043d9802f01d244ac3a181f91b8e217c6d382d12136249a017c6b100120004374868100521ab46ef8dbd1baa371c33982ed112243e452740298012000437486810052376400186af0d321ba41e6802f1ef200c40f9402f80060f341e780091bbe000c0008dbd1baa19cc83c8da71b9637540008dbd0dd61ba420d825f1ade0ff41218b3a805337640148003005e0f3c01c85910b4a00240008ddf1b0636f46ea8dcf1b2a016c0c18267024e036c210803f8f6a12c201cc02f0012000c0148001079e0f3435686b10a2e12dc01c80e5033607146ef8d831b7a37546e78dcb1b8e016c13380db084254941a58799007e372201cc0090002377c6c18dbd1baa373c6e58d9504ce109402d80db2a4a060c094402f878e000a014c003005e00a401c8003078e373a01cc0290012000437486830d2e1bfc37586990d3a1a6c6ed8dbb1b0213942d68dd71ba63734133842f00b6064413486730fae291466b8ea50bd21922014cdd907424e0c35686b10a2e000c37585b11b8e41ac014400980061abc3748009008a07cc8c2803183a6515a004c0090006000437490fd04be033a014c0030d5a43f48bf82ec8013000c01480e521f6002435880670006000435786e90e8607946d340099b8e000c01480e500021bac35786ad0dd200243a190fd008e0bb41f2841b005f0f3c6ec4009801218ec85188210e2600bc2768009000600a487d80010d2e1ab435886e90d3617d401c961109c2097c12c844104fe24ba017c4ed00061a5c35686b10d363aa4222846b078a138433a8a4e801318ec2a993c700021ba4001802921f603940cd87e104b21ac4017803120020022018c06713de13fc5a7402f805e000c014803120d635e2018c0010dd2000c01490fb01ca066c3f082590aa606a435880670d5e0172017c0010dd2000c01490fb01ca066c3f082590aa606a435880670d5e0104017803100bb16949a3820c808318ec9e3403180021ba412c86b100ce00bc6dd8da31b5e08e44f78b4f02222c22017c6b100ce291c11040298d62000c3758028800701bc01780030062000437586e90d361a1c340846f00825a3c02e404180061ba400091230d021a74020803125ae000c00086e90d0e11bc01780410d5e197493093ee805f000c34b806f1a421a740378003005e11ac01880410d2e)) (q (ReplayFast.packedGroup 6 0x942037c00d061e0c1c03a806f14f60094087407595d20094544406f861e1f944a18a86808715ac56b403b89061214352862d0ffe121a01cc0d70321003604f862d22da019c04f800510361fa401c800d007618b441480432c0e215c0f1802f0141010e021800d00ea01bc0fa81c880df027c316800510361f3415b88a9045e480c188814d1fc218ec31083dd233601ba03ac03900ce027c316804300760034002881b0f9a07d460e82b72406053413081c72ad6000a021c09f004a00340fa803b011e019c0218c1d00ea078c35a8c1506762dea03ac1f500a9010e047809f0c5a1a24072810e8077003404f82ef00761a24012826a8077027c316803b067e00e4033882905de003400281f50b9e1b5403a83070e220094021826b175a44d42e28ba512be000c02a8b170a8a03a4696809d24723394113846480eb019c0fa8307176500fe01f84508077003401d8857274d00ee0fa95d0801b00340fa8039197203540338cbd008632dc04f88a900ea1b92006c039001a0adc04f8a6100ce001440d87cd0fd218b40479203005e09840a681c703c6000c1ee88e10ba500360ec8039000a20647ee88210e26206c3d48067013e08dc9df8025055a112c7b397310c76099c0068bc3119e2df435a8e350c5a460c1ee91a507fe100401d808d0e46112418a855d26b9003600288210e2600e49df809f27b600941568f672e62099c143863b08960cfc0ec806710361ea43f48237060e242c61686b50c5a460c1ee91a507fe1004045803b011a0ddc12f87710e4e078c3b6875b1e7216ec0e9800d191a043440541d983b2497c61341d98072019c9df80432c4500e604f815f03b207d4002881b0fd220647ee809f0b9e08ac0fd9287007107ee0338203061604740fd8c688407019c35141fb800a206c162838283b307d402a809f054229940fd82ad000a080c04f88191fba023c0ec91a10061080e033808f2c4507ee0f1809f03ea001440d96a506f61fa4047923f1efa07ea0ecc2a10c66001440c8fdd02ca009400181d904a107ee60c8307175907d6081809e83cb11842a483e90701051655a814483bf08b470341d9966e2a020ebc56b00cd027e04f85cf01620f920eac1650005074e002881b0fd23df441087130ec2081c1048289037619da0e5c3070175056e29b8002813f027c2a585cf0daa072a04fc1d300ce5294a39865b013e2c9c00282b70d12269c0018b5d02b5074e2e786d508fe07e20cec6a5033900f601e922c839b314ca45808f1945072e09781f8838f0564117885d2d96188416f85c51d35071631981648107020c7bf41c1814618e4400825f1c564ecc4cd41bfa99e3f5a0ddc26704de08620dcc30b00f1047e25a879680f306e408f836d18fe516431981bf18be253404d82e70b6e2e4c1838c0102ca039403c822f2e16000c25e8c7d190e04742ab86bb06f604c4a64863b0dea20c43f495e50bad047ea2c81bf037218b47918c7d071a300411782610b9a2e4c0dd8c7f190651640df8c5f157e467c08f8287100a5cc20dfcb93061e040c59141b98372321208fc7e9023e518c17341b98daa06ec63f81b9023a288c002881b296602c462f41bb97260c1c6008b93061e1f9459141b99726153c187818f164506d627e81112095047e08f8c7d060e30043e687e9061e2c8c11785c5039e18b43118c870eda0f7434792a500dd047e08f95d51909047e1838c010b9e0c3c5918cfb045e073c31686e51906321c76c863b1fc248ac188828705790006000811e835b0004a7e41a380020b520cec0010655066e00085fa832f000447241918002432a0c7c00122ed063600085f2831700041114177800239020b6c00105ad0596000930880c70004031400f8002003a0afc001271d054e00081de828b000422a412f80024702096c0010bfd04a60008e10824f0004b444125800211a2090c001262d04560008fc482070004af940f580024c7a076c00123ed03a6000899681cf0004b1040e5800257aa070c00126b503760008fee81b700041b540d78002485a067c00104a9033600083668197000480640c980021aaa05cc51d29f6166a058c001114502b61658d52814b000482040878222398497f407d80021bba038c543000501be130800280630004150863315024c24001c0030dc200c4aec8002806300c4001806f26662892037c071006201f4043806f0ab23222043c031010e000a03ec031000601f4043d33318f501f60388031000601bc6448b9500fa355412d407d89ee1af47fe871f0226044418387b9024225e43ee82710b3639fc03bc317035a1e0c287406fa666000a01ec38b073a2612018c001061600c45ea86290b7e237400186c729e65b3c10f8367061a187c182803d15f900c600195d90061016e3af959e806300041858251000600c45ec81fb0b9e026c3138bd7061a2bf4af9970b174e17345db96e5060a1fc45c0878b045e22a48cf8311050e0d1c0d782ea80630c2c54e88dd03f608fc018959b100a200c3f48fdd060a2e04a5380398c5a08bc454820115f20972018c30b03f608fc31e8bd70c762a741488671067e00c4372943a8063173c285402f84023dfa012c0012bdd000e0388001005e016c01280030c4e57ac01c8031013e561a018c003164900be000802f07460092017c001005e016c0028025000601bc9c7803112a6) (q (ReplayFast.packedGroup 6 0x104867874120a2185c4a18ad10a2e44ac1ec4017a75a001c3148013002e05940484041800e004c020801700864eb4a55856b012101062a7812f0082010e006801315e50106003801314aa4eb48369197219e52dc3a0863b128609ac02094ff161501060028013128609ac2b588210e2600c40208c3701750106ab88f671665001e00380130cb623a4033401380263c2400980670a9e04bc00380010daa07e431485bf275a07847e483f6802702c40218013275a1f9402091971d19010e00993ad0fca0172009c001011e0adc530806f0a9604bc03a801304c208bc01782012406533cba781590085004e36a806f0a9604bc00940758daa01bc2a5812f011e0462037c06f0c5a18ac313807480df0034000800510361f34037808f001a4112037ca61056e023c130822f005e08049018003299e5144ba7814d02b2010c49c86552eaa220431086a507720f748cd851f19e2155c1564043a2e63a6c80993f50bc638aca64403f94aa4bb42f3401d975a2ecc5bd9601171d002e628971d182d00060058001003a00fc02180750c4e39b2021c025001500fe0058009003a003400082b715e5002e00082b7003a0034579810300020adc00e800d15e60074000800d056e002c91f8c06801718b400082bb05720adc354800510361b4400e85c5001a09ac005803f067e01540f1819703ee014c025930700860c1c60b892518a2309427d80871481010e41187e3001a2eec5f78bab17d613ec4af92672596000a01fc001056e0074021400b80020adc00e806e80030074000803f001601d636a83e503f1002e01f800100ea007490f86d10b8a032497e8d1523a20f7423a800510361f34006800b23f602e2005c6d10b8a032497e8d1523a2189c23a8005001a2b54086800b1f0500fe03a85c50da2032423a800510361f3400e800d0ad6019c01f865125fa487c07a403f8ad6019c315800100ea171436880c9000a20647ee88210e260074018800d0daa05140f280990c7603b401f934c8133171439c97350e5e124c08281090242050a01fc553028a11842a48591003a15ac033800d0b8a026400080750da2032400288210e2600c40768fe1062200fc685855f00060fac815853b072200dc7629252807f3f840c983f5000a2084389800d2a8e22b45a986770cea15841498265007d051600e856b00ce00340008075000a20647ee88210e26171401881451df218ec076934d1a62551c8cc8b66828b15ac033800100ea171436880c908ea001440d87cd003a003436a80030e5e33e428d851d07ba053469f8121a8de07e207ad73507ba02e605c800281db2dccab88d4a81ab0324baa96cb02420dba000c0250c5a01d42e286d1019211d4002801d001a000406a806715aa0434076812101ea09aa090d6cb045e048207ac075003a003407a8559186503d6033801d001a43ca076c001003a00142e286d1019211d403a862d01aa019c0068ad5021a124441187e301ea14d4295920301da19441358599088a46bc60340eda40609ac006862d10461f8c40c8fdd0b3606a4076934d0c765d449278fe481eb208c3f188191fba003407a410d90461f8c40c8fdd10361f34006800319f2146c1ee80f5a5fa460c31d934d1a6a03b666487ad1a9503562e286d10076032205cccf90a35000603a801d0ad618b42e286d1019211d400288230fc6206c3e6800d00ce2b542a880a3000203540018cf90342401c05c40d59dae17140ef814480eb01d408180d481af171404c80af017e08a474940d580ea18ac2e2801d275e03b436880c908ea0354072800d2b4d035631585c50006019c002801d001a2a14ad0407581aa007403a40d581aa171407693af01ea1b4406485c50c5a1d6400e80670daa00340018475000a206c06b805503c609ac5428a772c462fbc0438a6c81af17143ac801d0455035601285c501da1b44064801d0b8a1b541f281f925fa1b3c1b7401d94aa18a40b5801c814f3ea41e6962e80c31b541b88060813f072c6284075801a0f94822406f800e010e0068c06806301bc02180311521010e018800714f900c602187e5006101be02180310fca00c403a806f16ba000a037c075008601bc2ab809f0ad6501456c96f32812117204fc06f008601d431a84fb20a6206c41187b90f9a1f8c0ed407580864eb48cb803100ba3a34020405d8a8a057403a4043801a010c57880071589010e018806f001a010c001805d0aa615648db8ade80bb010c001805d006220b418893548087017482988230fc620647ee881b0f9a1ee4018800d00862b3444482ef00de155c8c693231b1220b43d68447089a0614138845d014e1d2c0c0847f15ad0176037800d0561010e037800d00ba075c57890531036208c3dc87cd0fc618ac04f800303b6010a04fcb5d00610176037800d09f6010a018c00d013e5644a79806f2562027c01884fb25f100c6958806700de027c02e845d0dba20647ee830700622aea02ec06700de027c36e882110461c4c3f1830710fe2ab455d830f1ece5cc493387ad0ab61574321830b00b9027e06a92b1013d03560068aa0813f0034550806700de16449c38aa920a6208c3f194f3275a2a5c04f845d08961eb453d918d0aa607b40f782530005027e0338aa900de16449c3905310323f74018caab006229ea045d6c3000501d691c901c80df00340378aa11286) (ReplayFast.packedGroup 6 0xb7c4404131822604c46fb41b5836a01fa0e5c043089600c20b2c19703d200340b241c78a32124a0e1c5190b15000e29c8002836f14f400141b387d6000a0abc157000506ae29a800283370fc400141918afe000a0c3c527000505ae292800282bb14c400141318aee000a089c57b000504362b280028203057400140ed8922000a074c545000503962448002818b3b5c0e14029856e00a2017ca61005d02de05b81308157298437340a588a611f2048ced7082901ee2298ff880cf03b40c34029acf2101200ac4f3022500360068711000e03b2006c015032e00340148003000e0094128855700f602442259305030218b4037806707ba460c31d80a510063d9a052c5571fba44e417886fa80cf0244128800311d2019c086916323621fda03dc0290006003400482510ad6019c01bc07b00fd00a601480a5012100a605c83f50052001c0a28545015618ec9f297510c5a08a48c183f107de039406281b702ae493c01b819081cb0fbc01285451f8e4ab426440ab804a094422583f5001a00540cb88e900ce0434055809f272e02f42a98e2107ba1fdc3d7880d0ce902f63d687dd0fb61ee4a6140ab89de1372014c091002a065c0068181004a0944225889b11d2043200ac00729e60244006802901da0514388802504a202ac0c080e500ce4e5c012825108960394080898b0aa63884911863d004a09442a280b9017a16fc69683f1035203a468d801503550406128809f12ca3f52072c637017243aa055c63701565a9c03340ab8e2202440128637017202ac3dc8095092a027c4b281b28157125412880b90fba025404f89651479025631b816a805303b40018637001a1c4401480e504a1020e225809080eb5b2c25185c506224f140c040298c5a1464a7980910b9a00a44748066805312542df85570b2202e401493f107ba391431d8075106e1f8c3d68965043e066a03ac0b927f2525c0c0816b013d00a62c880b90fa61f3441b87dd27f21eb40c0816b12c9001e05c822f000e1c4404384a32d5e0bfc21e861502aa24e40e5809724c9001e05c8261000618b4117823701561f940cb8007067e0094af4810108be094404a800d03c6155c0c091ed0a45001e338862d000e1fa40e6808307ba071c8ef400780ea001c784800c800f2014316822f0052566c00341cd84c2000c3f487cd0106073400640838fca065c0e78083132606020e6c8e900ce466c9f8814d04a2152c17c41cba50a30ba0e2c6c7079e40da0ded4c104b506ee913932701d9068606587d481db05140408120810f11fc0438633285200ba043c333020608bc0af83110fca020402a93130302065c2db81e301021aec0d0830b010e079c1bd85d70fce09847ee80ed0df106862db810d04a2175c3f382611fba0d8400140c1857e37ea02ac00d06160152040c1a1010208a40dd80c124fe0a8419287c8837749fc5714081825e49fc15080812222449402581bb038a20720ddc04b081e4ecc74541a18c662a4a005c307001500060009432832f00040e64029800200a20c9c0011e5101fe000807e830f0004a0541818002164a0b2c0010735024e0008092828b00046064143800233da090c001163504660008cac821b000451d41058002517207ac00119cd03b60008c908177000459740b9800223ea055c00111e902a600089c6814f000461c409f80022f3a04cc001197502460008bb0810f0004633407580022e7a037c0011715019e0008bc080c30004575405d800234f202ac0011961010e0008d5080830004669403f8002316a018c0011a8100860008c1a803b000462c4017800230aa009c001126d00360008bfa8017000455c400780022a9a002d1e7000500060098007002e002c006801d00422f0c5be800510323f74000815f0102161401f8b911d6e2ed2000c00b003a001c00680211786004c00288191fba20843898001177a2df4a798ba3177e18f4a0496012a023d9c2a9811d088a4ad4128401d803a00864748016803b002c00983070a820074000800510421c4c0068013001653cc1838c11184e0084b8e8c288043002c00b800d002602049ed401d801a002c0038013060e4ac4616400d8086008400b800b000a206c00994f3275a078c021826b09f6010441187e310323f7441087130ec21ee43d481ed08e208dc003800100620074006805511fa2ecc7b397310f5a499c31d8e7f03760a4c2a981871c8a094c22483dd00061c8c8d292f72e5d015600b800b000a004c9d6804304d601040f685bf08e218b44af94090766000a00ec01d0b6a3d9c5cd863d1741010e01280168083002c4a1800510361ee400b862d001616fc00093ad1f92295400980310daa09ac27d80210e22020499b8e8520464ff406482472112029a010c0051036002c00994f3275a078c13584fb010e0182006c017001602044a184950b7e18b4003800117ea2c74128895f0612000a005c0170c5a001c00980410ad2002c15080b102ca015401085cd103a467c04e804f045253540de81b715c5002e0058013001a027a020c00d0026301a005c017004a001c000800510421c4c3388013001a0104879804300ba0c1c627800b021d0176128971d17d1010e009800d015101060818017802e12cc02140178026003457980b10026001c9d680ab0026001c00093ad04ae16fc00b8a5507e203a475286290daa)))) (q (q (ReplayFast.packedGroup 6 0x1f404e9210818b000402a85751fa645740ba409b8136000205dc05500021b840dc40b980aa0584001408f80aa0582001c00300d600041468003016a13f404786131f66035c0d4859f0fba1f34286805500f20c1405c408f80aa02d414684fd000603b400980bb00f21af42ac84770b321f743ef87b90f8a49c42628135011d02ee0098313051a13f48f087dd0f9a06bc04780b980da2dfa047c5910de215647e78f2100aa42e2040c50d000101b615b82fd029a52b4080400381160b4402a805d016a000c040806d02024f6a036c055016a017400180810622022c1468613176a04740d782cf091601b2040c0550b221bc4146808f25c659ec0408100811f000402a828d09fa0c44023808f035e01e428680b91da1023e0008055102213f41888047029a1bc405d859f0fba1f34a5681012c9242dc4c08fff1e1e1a1428684af1505000e02a831100ba02d42c8828d0c26031404080e9011e5864001408f80aa03a42c886a901ca54a495040818b221bc42ab8081011d031602a92e322d62042047c0551d423b4c09a81371e3e45ec718405d851a015405a805d06221644309808f02161bc40768079176a478482587dd01d203143dc937b013d03b6370800081ab0154b91811c811f000427e86e1176901b600e8bbc80bb02d4146805d09fa01ae0008055037a22a49ed405d80aa0004146810b016a01ac825811d035e0c145be82b725d201740b18bb50a1a3c72035c28d021602d406280d500d6035c03680550ab216643ee87b924e2047418292e916f901b60368313035e478477087df21b2023a036c05500da000206bc0550002089478b81af00db143403c406b818a03a408580b5035205bc2cf87dd0fbe1ee43a28149029601b40c480f702a201ac3a482250e7e04aa036c055000202d42c892e30a1a02d42c881a90b3e1f743dc86f12c363bcc001855908ea127c5da406b80aa02d42c892e30de203dc0a887490e961cfc39492d3096e1564938961b023a2a64732806d00d60c3404640d580aa0a3406280e9021602d42c886f11f663bc406a81a925c6167c3ef8745029203dc0a887490e7e4b4c25b85592c363f2a06acf1d035e3c74ac187b301e203e471790ab1da1031602a80e9011602d40b480fb02c6055c3d98d1f018a38bc7ad8f1d027606bc7688a9505a63dd2062c0010a1a04cc02140bb9d5a02ec78e40bf9eee084c1088e33202e3e4a05dc139027a39ea05cc1351d3d02d60538250815351fc00040a7abb2000204fc003036e10ecb66409580aa29f2045c86b0001022602a94a4810f053485d8100810b015456440759aaa0002018c4790061019e35d86bd05cd0156999800080873c84719813b1da901060838250807f014c0d6403782020bf2012d283255d008608e807909de2b0a00ec0010a1a388a00bc4f709e60ab2009d7030001004688f8000801b021403a400b8e561802000c0010c5a0222000d16d0001001e05f905680030224000800d02060042000c01d0002022400383070082005a000c089000e002c02a8089004a001c1838001021e00fc00981050326029c4e0920d0f7218ec31e87dd030218b42cc9183088a022c03340138112001c02a8025060e00fc009810f000202a404a8197070e3ce4010883100864fe40c080d7006e18e40434095800e004c012810f00aa53cc0108067012a060431e86bb013e40a42a98557000a03a407291470336056a054c089000e01540128307007e004c08781e302ca53cc0108067013e02540c0409f8c7a1aec8148f670aa6155c40280e901ca1ea40ad83dd0fee0dd4b6f4067821e112c010405580aa019a04cc1b3082d024e1ee87cf0365022e7b781b2810f022c086811300e225fc0d9808b261e04c2040c1a7038501fe08481c68087154c2ab808a803b02c4008c01d05de0484021807f096e024c2c88087003a06ec2fa8517060e020431681d523f20bc40089153065240249248fb280ff01fc00e8099003a0c1c04386cd0172027c381832d00220b3468d9008813f160c05c80870b02346c008900881330c1c04f40938a9e0074177818f0241021e00e82ef0289010e03f8043004a094203fc0870039010e183801d803a010c00e812080df1a940768f04803b01540098145260618b4018802122da005c366806f03760074087807f2aae13f43dc934e81234dfc05a83188113010c09040238a9e23a404891e50112540c028850720aa1b4c2408023022e196c15b818a8047008c2ef409181121b4c869408991d20224090408f8e8a0522044c8e90085021e177812081071b344c280c881030944041871080eb02240db4061805608cc6828623087a23aa02ec6bd03624fec8fc4055800e010e04780ba800f3c2401280068083044403f4007800e00c6074818e800f09f4021806101621f94018814d0082010c0b2800700ba065c47480f5055a100c2ec88310fce1f2cab580748087010c04780310082001c0c781190616153c22581b50239010e4748041029a00c405882b70aae026491887d3106e024c36885c501a9010604388a880630104018822f05fe031402a4041816200c43f28155020208bc2e2862d01225d54311809711d62c5c7bf40318062020402a40318fca065c05880410c5a06042db80310152010c0e580c1100a1fa42e8916d0285030611780c10c5a19d4b98863b050e) (ReplayFast.packedGroup 6 0x3c02a948d03b20004098807b039605140258175033e02440748d1e809707bc0dd813101c6012c23981030359072e04582d10395003e00081310d4a1aa40e981e7001e072e46f8778812307bc04841a381160b3c0d1874c81230244a2f4021804207ac53c4021851600820e2c44b01b9064ea9880d681cf0c2c03c920d0231038618580f4817304fc057c0e901c1026617e8037029a14a202ec5b700f203dc08c84770d2a204c1bd94810c6203f2010c28f08b9007e09592f0803701c404c40038116000c0e580a8800701d400d8003010a02e4751805d06160234076802127aa01e2001c003003e01d400d81ef015e0204717819306160464073808c8327020471781ef15320944073c4fd0ea902be00d8054803f006c076801f00ab01ec0c9401f81163a8c413807500363aec0e580ed010a02e4099808509da04dc90980052096056a00dc07500aa3a8c001801f0cda006a02acea30116015441380af00ea3aec0e5956901ce17141074055800638ca010c055004100060e2800083e30154aa141ef88a600020f6c575000106fe02a81be8033015400c41e7865e00020e4c0550391079602a84d683c30db4000419f833e00020efc05527b1076e02a904883b3015424c8000814b0154052800083af1eec000417380aa05ca0e9c3d30001074626f8000839f015413941cd936200020e5c0552111070e02a967a837b0154aba41b980aa0c720dbc05522b906d602a8fd2836701548094199833200020d8c05515c106a602a8aa4834f01547dd419b80aa4f6a0cbc0552295015e02a805683270154555418b80aa51ca0c4c0552721060602a939882e30154603416f80aa4b3a0b4c0550cb5059602a921c82c70154822416180aa28fa0adc055258901ee03d800082af0154a16415580aa3aaa0a8c0551d61052e02a93f4829301549714147abaa00020a2d5930001050e02a951e81bf015406f413f80aa54da09ec055166104eea41800082734d6400041378a2a0002099d037000104c63638000825b1b14000412b8d860002093c5130001049602a8c688243015464b411d80aa303a08dc05510a901e602a80788233015408e411780aa318a08ac055171d044e02a8c64821b015419e410780aa3282082c055192903f602a8a1e81f7015451440f980aa28b207bc055144d03d602a8a3081d701545cd40dd80aa2e7206bc0551529034e02a8b98818f01545d040c380aa327a05fc055194d02ee02a82a8811b0154561407380aa2bd2034c0551651019602a89dc80a30154595404f80aa2c7a024c0551931010e02a8cae80770154652403980aa25b2019c055195500b602a8c9c80470154605401f800214cc00f8e33104e02bc75d956901fe03f4b9e401f80360004299801f232e3aec719401f80aa000431b836d2516022c2998e331d76422410f80ff0b7e0322001cea300d2007c001801b00aa00040459089004619b408a8513094e0f6a011c0010a66015491090890b7e039a00dc0bf1ebd000e00080550006007c0348ea30d8e004c289941700360f5441f88d101f603f407382e904ee018c01182a921920db493680dd2785008e03483d5020616fc9e1401b80020154363947f1d46004c28984ed0eaa006c0dd808500ba02e405d880f0f721f74a7a83528037000402a8ea3003e000c0098513282e14343aa86c728fe01a457090130552457400d83bb046e17a4011802d009e0124019803901a2116201cc0730e321c6c83f872513a2023472a402380aa3a8ca0b90130776498c4c2811b01fe00e2001c0031f25007e0018ea30116007c01182cb05a60b3c75f8f8d02763c3c0b8816f02c601f48c78e5f1dce0bf4b7b8f8100ca3cfc9a086372181008e000805500d23a8c04586c70596008c01d84a7019a4854096812725aa521408182a8807700040458ea300d2007c01186c705a60b2c13a83db07aa143428983b10bee04b407381c700aa03a4034807d272603ac02140339d6a04ec7804023800209d4011401f8002000c0348ea301163e4c13a801f0047049410784a72ad2144c1ed401f8002022c75180031f260b3c16580690416008c0dd903d003e59841ea4023800201542f48ea300063e4c363947f01160b3c13a805900d2008c338836d20c21b849a0941729de4b54b04867f0c664e4c0f880c724263d247b0843f1eb9008e02a8001051a1b1c1658275221e3f4c00f83db07aa143428983b10bee04b407381c701d20c1c0bc81010141007e02a926300a2129c01c400380060dcc00f80031d46008c3368f5e804708543aa8f5f2ad201a491087fd01f257e40b88042803f000c10a8ea3003e1d54000851300460dcc7ad8033027e45f475a40339eb6051c780401f80020154299856b1d46022c9308b17276607cc844803b0a05000e03a8ea32ad2035c07b8ea30006035c069801f1e5e00cc039871b0e4a1d54b1280f9221a3ae472a813b02de3c2a00fc0551d46014404594172c4a0b3c00f899f1555000e00080d701a601a4751808b01ea03dc1ed83d50dbe1434a0b8f772cc20b3c38080850006030c2fb80e7023656040168073061e1c6c392808d1ccd030e1dd80c3041d03de10b8f5e81eb55a475140d79d46035c078d1550cd9035e75182871eee00040e893410bb60e1406b86c301ce23cc4b440d78002074402783930d8e039a04ec10302fa)) (q (ReplayFast.packedGroup 6 0x1548278b8c805f01d48f1400b802204c400a800d018e04cc03a81190152094404080791ffa18ec00080eb0c5a063c2e291830206002c074402589da04ca00ec16f00ea04c400880dd177e00345fc8015056e02a412881af0037352401f401580ea00440068131015203b41288015023201e403980c712f20c4401b8154802b538c03a8251035e062c827813e8023029c03a8035005e0c2c08c8025001a00540b782b7007200dc1888011003600fc9398971003900fe0809202803b0d8400e80be806f0adc01b903b00d900e603a81190352062418880410f6d005603a8307005e0c2c08c802501da01e407386bd0ab225e43218641235200540c28076806b01d41858119005e13f40128131012a0c3c0b48143056e00d40b183870162013a01ac62922aa4eb42df940106ea033402991970192024c03081ab203900be2e0807506160464183810f011a00d40828387022e028c2a8974f005e19b40ed4035860e1f94087402581da0c2c03a800d0232010c01c8079026213cc04280a9005a0c1c938811d0f7a1edc3dc82b70fda1f2c3ee802500760224a798087024a0bf444380e900de027a013c10101d205e200cc1af074a4782003c62d045e06fa000c027026204cc01186450c8e17a4378863b0c4e19fc340800101de03b402380a7016e0f2400380ab2ea20a6c953801903ba018c086817f0c760c8402c80a7007e3c9c01a80d108921c6486d81af04d5011e0768ea50c4e02dc30e85cb077500fe7db85ed1ee1009e0538023072a18f40118075061a1bc431d802701e62c145df81af09fa00fc4cc831106265abc5c4403f8262154c2ac8557179a02040728fb500221392013c30b0047191431e86470c7604c4054803f01ba04cc02480f909da020409380790232203c18380270f6e008c18880418f9601b201fc0a903c201d407694850266046403c84ed007e010402389110e3d011e0698123022901060f081190d761bc407d80f301fa16dca3482c100b9009e023909d135625e406c8183026a009a01fc10504a203dc08b85b70a21006631d86270d0219fc2f486f106221bcc98e81a50632067430e8187025d001e31d86810de200640b28275000e0774379931c805713f4020401b859e022a008c2d1011500160588011000a16ac04d81bc800b00ac0b4808b000a051c015803f03be491c0f9816702920adc17e8301059e49e400d403f80fa022c0a3804d025600fc02b82cb01b603341ea40578b8e04ac1d88606807f00fc045802b000a07cc0a381df248e006c026d0fd20d605440ca817a807f022c16582cf005600440a381df0256013417d82fd006e17140a9860f02b2073401f84d4809b05a4015c02b056e063c0b39202807f132c0e3402b8022049c081809b0116051c0088143000a04ac0db803f22120efc05685c9019a04a4015804d2d8900fe0cd8147001a070c002803f02e205bc0e4837b1dde3ebc7dc82f10cc500fe0b3818e803f0a34a0a803e800b022c0088147029216f4276812b001a049c0768a5b2c3645541df8397070a02b42e4801f0c020b3c52a93ad0c76195c52a8375001a04a4002826b03c207240f2816f02ae155c05e4055a52601e2025d4f30cda015a022d4f3038100fe1878064807b05347c881008037182404a400f838a0452006c139010200349d68055001e0f34006803d007e049c1e481bb0036505c25393c3034642c405d8608807f022c0f781bb026206dc0cc8609059e024200dc08b00aa003c1e6800d024e00f403d81bb0262006c04881b1033e1824b4982cb034603340a5839e8037022c0dd82cf0672006c3048551036a4424b31403d807a07b40dd81b503de06dc05d800f001a049c9d6810301d2442441f817c807b022c02a800f079a003430482cf0346517c0ae816b03220154006800f079a18240f781a3094e037a00dc08b03de06ec1678609017606dc04e400d8116003c098801b094a12a40d0803d245a02cc00682c90121006e01f800f0792012c3528365008a296c31c93b3038e01c4067801a808b00fc007804b0106129c1b28f0903a201bc03f80a5008a1de2052c1ef03760312022c08b001e07bc025803f1e120d940e8808300de09ac02284a7079a015409880a5033202441678e8f0222066a052c08b001e012c01f836503a2020c3528f0502da129c1e688de8107003c25381ef032d012e0298131019607dc2ed838514aa020a022c03f001e0d940e884a70d4a11d414683c9079a0dd42768045093a1ee43ee808b09da07bc0dd814302de0724782844b24ce05b44364045a3c6046201fc00f026200fc3b5919720da12940e381d4801f003c03d8168801f3c24007812700aa01141ea804b01c618240c7808b037607bc0db81b1020604c4074809105920294098941702ee3d52071c08b059e58243a640a5811607bc0dd8131036606c40f681b501224dfc0ba82c92cc604ec084818d03ad012e0078127008a0f540c781ef0286040c09886ed01d21cac0258b172e5a3d52025c21f2552075a022c1bb21fa029492581cf008a43dc8aa9716801f049c02a81ef03760764025800f00f605a408194eb01c603c4a4640e3811601ec09882cf0346517c04880ff029e05acac1400f8116012c0ec81ef0376003c16781a3028a517c03d814f02ea038c239814b9fe605a2025c1bb03da052a007c1d9024e) (q (ReplayFast.packedGroup 5 0x2f24277815f04a1002e008800b000e2c02008c00300ea004c00880ed01360014053828d04a207c41868b0315f600047fe4013802206ec0444011814e0a34128863301da026c00281af026204cc276801300ce00441738001237202e2009c075026204cc27680ed013606ec5e18bd117ea16dcb7f8bb322160a8c05b80ab02ad004603a8005035e13b42ac94811356166c3dc83110fb63f74a4b863b290a01acacf800f0391002e1868005800a026c001400581ae001c069800500e603ac9da87e71fba002c06e81bb01da031c03c8023292e02d2005c0d701d60014039800701a642bc00680c6800b0034002800783c2000a002c0d3018e004c03a811909da04dc0408003051a094403c863329023ff43dc863b2b3e521408a4003800e000c00287e50ef1001e001801e800b000c00f810300ea000c002828d0262001c08c80fb01fa0b1418388050142007c00580a901ed002e08d844b0181001e0018344800b0604001c075000a000c088808e800b03b403a800d00060014053800704a20c440058011023200bc0d7800e8023003400280a704a2000c003800b0262004406e80c701ae15647fe86bd0c76000407589c50b8a07f430083a1137e1f1c3e287610fbe166c2cc81410ce60872008c00d000a029c1288003000e002c18881af001e055c053825108ee000c0028131000e15647fe86bd06265c2431d80010fbe2e1c3e290b30985003e15b8098801701d41888bd100f22ed418981af16fe00f4974400780ea00ac00b8bb4800b01d40028003014e09440068bf9177e13f400780ed17990016003819300ea003400180a7000e022400282510016046400780ed00f1003e84e81351355002e01081af10120d1c4d587890fc6180c2cd8553061a2bec581808101ca521a003c075001a000c05382510216001c5e180c7010a13f41488019088a112c5d985510146076c0224007814e0014076807504a2002c2228007216206dc022400b8c2601e400c82911535001e03a844b001e2e945d181af136d00160988024800704c40548075006a0adc0018005003a0054008825111521f9490180070622078c00580d5132213f40dc803c80172a845f4880901a5000e00a80350022003400187e517dd000e03a800b0b220034042801d000a00540088bf51786031c27e81af052252fc0018bb3036e012c748400b802202d2002c075001a004400a8035028e002c12882b7035e0014042801b15310016008801d0016051c12881af000a0a44001c075002a00d400e8011001a3c440d981b102e600a400190b1012e112c0138ba31a922eca01ac011001a04c40548251001606bc0098081005e) (ReplayFast.packedGroup 4 0x7000a0c2c0588015000601d407680790012002c00681190002003c319809b0226048402d8032801f026c0008160801700040028147017e057c18780508013000c000809b0185000603a8005000200240058119000e04c400680fb0076044400a81070c6602bc01290430f7201d408c80a901da0414247807880170c2c0024009800a0c2c0038001000a0c3c034400180ea0014047800d00120014000811101c1002600280010222007c0028001001607a435d82c100621e72000c0050016002400681e91e7216dca3187e70fde1fc43df877b058e0c2c34984a106f20df407a88310fea1aec00086f50bde003c00884770971003e15a847b0e1d0026002800b28c60014005800d001e13cc27e81e91e720e1c2db87ef0fe21efc3bd82c706161a4c34682b509420de41be8011027a00b40048124801f07a40079462802320c43fa80010dea17bc2f8842b00be07fc08f83a6801f1fbc3f887bf0ef64bea005c0050eaa044409880030376021400080ed015201d4002800303760214073815a800b0014008800b0026001c5f48147000609440dd80ed17de2f2414681a713560c14188800f1709004e00980b4802b19c4001401380ea00440038bbb000606ec0768bef17920004317400b801601d42768011000604cc0f0812d1776)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32870 : (runProg 6 (evenMask 217) (s32870,get4 s32870 0) p32870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h78 h84 h90 h91 h100 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s32870 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,(R (R Z4794 u76 76) u90 90),Z924,Z924⟩,⟨(R (R Z1948 u46 46) u54 54),Z5512,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2660 u116 116),Z6761,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4134 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5063 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),Z5620,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7080 u52 52) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4311 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5202 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2261,Z5795,Z2261,Z2261⟩,⟨(R (R Z3259 u125 125) u128 128),Z7406,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4590,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1739 100),(R Z5332 u90 90),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2444,Z6218,Z2444,Z2444⟩,⟨Z3610,Z7638,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z4828 u76 76),Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z5543,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6829 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z292,Z4215,Z292,Z292⟩,⟨Z1223,(R (R Z5082 u84 84) u90 90),Z1223,Z1223⟩,⟨(R (R Z2161 u46 46) u58 58),Z5640,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z7164,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z500,Z4395,Z500,Z500⟩,⟨Z1582,Z5237,Z1582,Z1582⟩,⟨(R (R Z2320 u46 46) u61 61),Z5822,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,(R (R Z7481 u52 52) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),Z4643,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R Z5351 u90 90),Z1765,Z1765⟩,⟨Z2482,Z6370,Z2482,Z2482⟩,⟨Z3661,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3978 u76 76) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 Z1087 30),(R Z4863 u76 76),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2022 71),Z5564,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2833,(R (R Z6915 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z331 71),(R Z4261 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 Z1294 30),(R Z5119 u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2207,Z5723,Z2207,Z2207⟩,⟨(R u121 Z3045 121),(R (R Z7246 u52 52) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z557,Z4429,Z557,Z557⟩,⟨(R u30 Z1609 30),Z5268,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u126 Z2380 126),Z5852,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,(R (R Z7520 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z800 78),Z4707,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u100 Z1848 100),(R Z5380 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2541 121),(R Z6542 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3716,(R (R Z7830 u52 52) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4022 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4884 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2067 100),Z5600,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u117 Z2862 117),(R (R Z6990 u52 52) u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4287 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1389 91),(R Z5162 u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2236,Z5768,Z2236,Z2236⟩,⟨(R (R Z3118 u116 116) u128 128),Z7302,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z651,Z4458,Z651,Z651⟩,⟨(R u65 Z1689 65),Z5289,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2418,Z6014,Z2418,Z2418⟩,⟨Z3512,Z7560,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z856 65),(R Z4774 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1894 u53 53),(R Z5398 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2608 u116 116),Z6716,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z943 u27 27),(R Z4813 u76 76),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1954,Z5516,Z1954,Z1954⟩,⟨(R Z2664 u116 116),Z6782,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4165 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1189,(R Z5067 u84 84),Z1189,Z1189⟩,⟨(R u121 Z2121 121),Z5625,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2939 57),Z7089,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4379,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5207 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u100 Z2273 100),Z5801,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3317,Z7412,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z716 7),Z4602,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,(R Z5337 u90 90),Z1744,Z1744⟩,⟨Z2450,Z6258,Z2450,Z2450⟩,⟨Z3618,(R Z7693 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),(R Z4832 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1992 7),Z5548,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4226,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1230 u84 84),(R (R Z5087 u84 84) u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2173,Z5645,Z2173,Z2173⟩,⟨(R u121 Z2963 121),(R (R Z7186 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u27 27),Z4399,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1586 91),Z5241,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2325,Z5831,Z2325,Z2325⟩,⟨Z3376,(R Z7491 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z758,Z4654,Z758,Z758⟩,⟨(R Z1788 u36 36),(R Z5366 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2493,Z6406,Z2493,Z2493⟩,⟨Z3672,(R (R (R Z7764 u28 28) u52 52) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3987 u76 76) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z4868 u76 76),Z1105,Z1105⟩,⟨Z2038,Z5569,Z2038,Z2038⟩,⟨(R Z2848 u53 53),Z6934,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4270 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1368 91),(R Z5126 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2216,Z5742,Z2216,Z2216⟩,⟨(R u121 Z3055 121),(R (R Z7263 u52 52) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4434,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1637,Z5272,Z1637,Z1637⟩,⟨(R u126 Z2388 126),Z5860,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,Z7534,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4751 u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1855 100),(R Z5384 u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2548 121),(R (R Z6594 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3722,(R (R Z7838 u52 52) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,(R Z4030 u76 76),Z141,Z141⟩,⟨(R u7 Z1141 7),(R Z4889 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2072,Z5607,Z2072,Z2072⟩,⟨(R u117 Z2866 117),Z7038,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4292 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1393 91),(R Z5172 u84 84),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2240,Z5773,Z2240,Z2240⟩,⟨(R u126 Z3204 126),(R Z7358 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4466,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1698 65),Z5296,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2430,Z6054,Z2430,Z2430⟩,⟨Z3528,(R Z7578 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z879,(R Z4779 u76 76),Z879,Z879⟩,⟨(R u117 Z1903 117),(R Z5403 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2613,Z6737,Z2613,Z2613⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,(R Z4818 u76 76),Z971,Z971⟩,⟨Z1963,Z5532,Z1963,Z1963⟩,⟨(R u117 Z2752 117),Z6790,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z270,(R Z4190 u90 90),Z270,Z270⟩,⟨Z1200,(R Z5072 u84 84),Z1200,Z1200⟩,⟨(R u121 Z2128 121),Z5630,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2946 57),(R (R Z7126 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z456,Z4386,Z456,Z456⟩,⟨Z1553,Z5226,Z1553,Z1553⟩,⟨Z2280,Z5810,Z2280,Z2280⟩,⟨Z3326,(R (R Z7442 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),Z4618,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1751 100),(R Z5342 u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2454,Z6306,Z2454,Z2454⟩,⟨Z3633,(R (R Z7716 u52 52) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1064 117),(R Z4837 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2007 71),Z5552,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2812 126),Z6875,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4231,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1234 u84 84),(R Z5107 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2186,Z5652,Z2186,Z2186⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7199,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u91 Z538 91),Z4411,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1591 91),Z5246,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2334,Z5840,Z2334,Z2334⟩,⟨Z3385,Z7498,Z3385,Z3385⟩⟩,⟨⟨(R Z779 u14 14),Z4666,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u100 Z1794 100),(R Z5371 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2504 u128 128),(R (R Z6486 u52 52) u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3689,(R (R Z7780 u52 52) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3996 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1115,(R Z4874 u76 76),Z1115,Z1115⟩,⟨(R Z2052 u36 36),Z5574,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u117 Z2852 117),(R (R Z6957 u52 52) u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4274 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1373 91),(R Z5148 u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2222,Z5750,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7283,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4439,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5277,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5872,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3470,Z7546,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4758 u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5389 u90 90),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6666 u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3738,(R (R Z7849 u52 52) u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4043 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1149 7),(R Z4897 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,Z5611,Z2076,Z2076⟩,⟨Z2878,Z7049,Z2878,Z2878⟩⟩,⟨⟨Z387,(R Z4303 u90 90),Z387,Z387⟩,⟨(R u30 Z1450 30),(R Z5182 u84 84),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2245,Z5778,Z2245,Z2245⟩,⟨Z3211,Z7388,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z691 78),Z4535,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1704 65),Z5301,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2434,Z6102,Z2434,Z2434⟩,⟨Z3546,(R (R Z7610 u52 52) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4785 u76 76) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),(R Z5409 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2635 u52 52),Z6744,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4823 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1975,Z5537,Z1975,Z1975⟩,⟨(R u117 Z2761 117),(R (R Z6804 u52 52) u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u78 Z288 78),Z4199,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1210,(R (R Z5078 u84 84) u90 90),Z1210,Z1210⟩,⟨Z2145,Z5635,Z2145,Z2145⟩,⟨(R u121 Z2951 121),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z484 78),Z4391,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1575 u27 27),Z5232,(R Z1575 u27 27),(R Z1575 u27 27)⟩,⟨Z2295,Z5817,Z2295,Z2295⟩,⟨Z3351,Z7471,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z739 71),Z4631,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1756,(R Z5346 u90 90),Z1756,Z1756⟩,⟨(R (R Z2475 u46 46) u64 64),Z6354,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3645,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3923,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z4858 u76 76),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z5557,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2818 126),(R (R Z6881 u52 52) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4251,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5113 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2194,Z5714,Z2194,Z2194⟩,⟨(R u57 Z3021 57),Z7222,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z550,Z4418,Z550,Z550⟩,⟨(R u91 Z1597 91),Z5263,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2344 u125 125),Z5845,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3413,(R (R Z7510 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z788 78),Z4687,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1805,(R Z5375 u90 90),Z1805,Z1805⟩,⟨(R u57 Z2515 57),Z6514,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3708,(R (R Z7810 u52 52) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4013 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u94 94),(R Z4878 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2059,Z5584,Z2059,Z2059⟩,⟨Z2856,Z6977,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z343 7),(R Z4282 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1378 91),(R Z5152 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2228,Z5758,Z2228,Z2228⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7288 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4446,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1659,Z5284,Z1659,Z1659⟩,⟨Z2407,Z5982,Z2407,Z2407⟩,⟨Z3500,Z7556,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4768 u76 76) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z5394 u90 90),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6694 u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3757⟩⟩,⟨⟨⟨Z194,(R Z4124 u84 84),Z194,Z194⟩,⟨(R u71 Z1165 71),(R (R Z5057 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z5616,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7072 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4307 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1490,(R Z5198 u90 90),Z1490,Z1490⟩,⟨Z2252,Z5790,Z2252,Z2252⟩,⟨(R (R Z3234 u61 61) u64 64),Z7400,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4571,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1720,(R Z5327 u90 90),Z1720,Z1720⟩,⟨Z2439,Z6154,Z2439,Z2439⟩,⟨Z3569,Z7627,Z3569,Z3569⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4790 u76 76) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1928,(R Z5416 u90 90),Z1928,Z1928⟩,⟨Z2656,Z6753,Z2656,Z2656⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z938 u27 27),(R (R Z4796 u76 76) u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5513,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2661 u116 116),(R (R Z6762 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4138 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5064 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),Z5622,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2928 u128 128),Z7082,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4370,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1499 u125 125),(R Z5203 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2269,Z5796,Z2269,Z2269⟩,⟨(R (R Z3260 u125 125) u128 128),Z7408,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4594,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1740 100),(R Z5333 u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2446,(R (R Z6226 u52 52) u116 116),Z2446,Z2446⟩,⟨Z3611,(R (R Z7641 u52 52) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R Z4829 u76 76),Z1044,Z1044⟩,⟨(R u7 Z1986 7),Z5544,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z6837 u52 52) u116 116),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u78 Z293 78),Z4218,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1224,(R (R Z5083 u84 84) u90 90),Z1224,Z1224⟩,⟨(R (R Z2162 u46 46) u58 58),Z5641,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),(R (R Z7165 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4396,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1583,Z5238,Z1583,Z1583⟩,⟨(R Z2321 u61 61),Z5823,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3372,Z7483,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z748 71),Z4644,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1779,(R Z5363 u90 90),Z1779,Z1779⟩,⟨Z2485,Z6386,Z2485,Z2485⟩,⟨Z3663,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3983 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R Z4865 u76 76),Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z5565,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2834,Z6920,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z332 71),(R Z4262 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1296,(R Z5120 u84 84),Z1296,Z1296⟩,⟨Z2210,Z5736,Z2210,Z2210⟩,⟨(R u121 Z3046 121),(R Z7253 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z559,Z4430,Z559,Z559⟩,⟨Z1614,Z5269,Z1614,Z1614⟩,⟨(R u126 Z2382 126),Z5854,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z804,Z4722,Z804,Z804⟩,⟨(R u100 Z1849 100),(R Z5381 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2542 121),(R Z6550 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3718,Z7831,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4023 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R Z4886 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2068 100),Z5601,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u117 Z2863 117),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4288 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1390 91),(R Z5163 u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2237,Z5769,Z2237,Z2237⟩,⟨(R (R Z3119 u116 116) u128 128),Z7338,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z679 78),Z4459,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1692 65),Z5290,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2427,(R (R Z6022 u52 52) u116 116),Z2427,Z2427⟩,⟨Z3517,(R (R Z7564 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z864,(R Z4775 u76 76),Z864,Z864⟩,⟨(R Z1897 u53 53),(R Z5400 u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2610 u116 116),Z6733,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z958 91),(R Z4815 u76 76),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1955,Z5518,Z1955,Z1955⟩,⟨Z2665,(R Z6783 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z247,(R Z4166 u84 84),Z247,Z247⟩,⟨Z1193,(R Z5068 u84 84),Z1193,Z1193⟩,⟨(R u121 Z2123 121),Z5626,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2940 57),(R (R Z7093 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,Z4381,Z440,Z440⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5222,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2274,Z5804,Z2274,Z2274⟩,⟨Z3318,Z7418,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z719 7),Z4603,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,(R Z5338 u90 90),Z1746,Z1746⟩,⟨Z2451,Z6270,Z2451,Z2451⟩,⟨Z3619,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1054,(R Z4833 u76 76),Z1054,Z1054⟩,⟨(R u7 Z1995 7),Z5549,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6866,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4227,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1231 u84 84),(R Z5102 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2177,Z5646,Z2177,Z2177⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7192 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z519 u27 27),Z4402,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1588,Z5242,Z1588,Z1588⟩,⟨Z2326,Z5836,Z2326,Z2326⟩,⟨Z3378,Z7492,Z3378,Z3378⟩⟩,⟨⟨Z765,Z4655,Z765,Z765⟩,⟨(R Z1789 u36 36),(R Z5367 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2498,(R (R Z6442 u52 52) u116 116),Z2498,Z2498⟩,⟨Z3674,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3988 u76 76) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R Z4869 u76 76),Z1108,Z1108⟩,⟨Z2044,Z5570,Z2044,Z2044⟩,⟨(R Z2849 u53 53),Z6941,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4271 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1369 91),(R Z5140 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2217,Z5744,Z2217,Z2217⟩,⟨(R u121 Z3056 121),Z7275,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4435,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1638,Z5274,Z1638,Z1638⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5861,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3446,Z7536,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1857 100),(R Z5385 u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6622 u52 52) u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3733,Z7843,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z155,(R Z4031 u76 76),Z155,Z155⟩,⟨(R u7 Z1143 7),(R Z4892 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2073 100),Z5608,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2868,Z7042,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z368 71),(R Z4294 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1427 91),(R Z5176 u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2241,Z5774,Z2241,Z2241⟩,⟨(R u126 Z3205 126),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z685 78),Z4467,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1700 65),Z5297,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2431,Z6058,Z2431,Z2431⟩,⟨Z3530,(R (R Z7586 u52 52) u116 116),Z3530,Z3530⟩⟩,⟨⟨Z882,(R Z4781 u76 76),Z882,Z882⟩,⟨(R u117 Z1905 117),(R Z5405 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2625,(R Z6738 u28 28),Z2625,Z2625⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,(R Z4819 u76 76),Z973,Z973⟩,⟨Z1966,Z5534,Z1966,Z1966⟩,⟨(R u117 Z2755 117),(R (R Z6791 u52 52) u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4191 u90 90),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1201,(R (R Z5074 u84 84) u90 90),Z1201,Z1201⟩,⟨Z2131,Z5631,Z2131,Z2131⟩,⟨(R u57 Z2947 57),(R Z7130 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4387,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1557,Z5227,Z1557,Z1557⟩,⟨(R u100 Z2282 100),Z5814,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3335,(R Z7449 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z725 7),Z4622,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1752 100),(R Z5343 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2461,(R Z6310 u28 28),Z2461,Z2461⟩,⟨Z3635,(R (R Z7725 u52 52) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1067 117),(R Z4850 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2010 71),Z5553,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2813 126),(R (R Z6876 u52 52) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4235,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,(R Z5108 u84 84),Z1235,Z1235⟩,⟨Z2187,Z5708,Z2187,Z2187⟩,⟨Z3018,(R (R Z7200 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z541 u76 76),Z4414,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u91 Z1592 91),Z5259,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2336,Z5841,Z2336,Z2336⟩,⟨Z3386,(R (R Z7499 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z780 u14 14),Z4667,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u100 Z1796 100),(R Z5372 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2506 u128 128),Z6498,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3691,Z7787,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3998 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,(R Z4875 u76 76),Z1118,Z1118⟩,⟨(R Z2053 u36 36),Z5575,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u117 Z2853 117),Z6958,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4275 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1375 91),(R Z5149 u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2224,Z5752,Z2224,Z2224⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7284,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4440,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5279,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2401,Z5966,Z2401,Z2401⟩,⟨Z3471,Z7549,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4762 u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1866 100),(R Z5390 u90 90),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6674,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3739,(R (R Z7851 u52 52) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4045 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u71 Z1158 71),(R Z4901 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2080,Z5612,Z2080,Z2080⟩,⟨Z2888,Z7050,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z389 1),(R Z4304 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R Z5194 u90 90),Z1461,Z1461⟩,⟨Z2246,Z5782,Z2246,Z2246⟩,⟨Z3231,Z7389,Z3231,Z3231⟩⟩,⟨⟨(R u78 Z693 78),Z4551,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1706,Z5302,Z1706,Z1706⟩,⟨Z2435,Z6114,Z2435,Z2435⟩,⟨Z3550,Z7615,Z3550,Z3550⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4786 u76 76) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1919,(R Z5410 u90 90),Z1919,Z1919⟩,⟨Z2651,Z6745,Z2651,Z2651⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4824 u76 76),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1976,Z5540,Z1976,Z1976⟩,⟨(R u117 Z2764 117),(R Z6808 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z289,Z4200,Z289,Z289⟩,⟨Z1212,(R (R Z5079 u84 84) u90 90),Z1212,Z1212⟩,⟨Z2151,Z5636,Z2151,Z2151⟩,⟨(R u121 Z2952 121),Z7155,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4392,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1578 u27 27),Z5233,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5818,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,(R (R Z7472 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z740 71),Z4638,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,(R Z5347 u90 90),Z1757,Z1757⟩,⟨(R (R Z2477 u46 46) u64 64),Z6358,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3647,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3939,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R Z4859 u76 76),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z5560,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2825,Z6882,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R Z4258 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5114 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2196,Z5715,Z2196,Z2196⟩,⟨(R u57 Z3029 57),Z7224,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z551,Z4419,Z551,Z551⟩,⟨(R u91 Z1598 91),Z5265,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2345 u125 125),Z5846,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3415,(R Z7512 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z794,Z4699,Z794,Z794⟩,⟨Z1817,(R Z5376 u90 90),Z1817,Z1817⟩,⟨(R u57 Z2516 57),Z6518,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3710,(R (R Z7825 u52 52) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4014 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u94 94),(R Z4881 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2061 100),Z5586,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2858,Z6979,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z344 7),(R Z4283 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1381 91),(R Z5155 u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2230,Z5759,Z2230,Z2230⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7290 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4447,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1663 1),Z5285,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2409,(R Z5990 u28 28),Z2409,Z2409⟩,⟨Z3501,Z7557,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z851 65),(R Z4770 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5395 u90 90),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2596,Z6698,Z2596,Z2596⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4126 u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5059 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2093 57),Z5617,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2908,Z7077,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z418 65),(R Z4308 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5199 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2254,Z5791,Z2254,Z2254⟩,⟨(R (R Z3235 u61 61) u64 64),Z7402,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4582,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1729,(R Z5329 u90 90),Z1729,Z1729⟩,⟨Z2440,(R (R Z6162 u52 52) u116 116),Z2440,Z2440⟩,⟨Z3570,(R (R Z7630 u52 52) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4791 u76 76) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1931,(R Z5417 u90 90),Z1931,Z1931⟩,⟨Z2657,(R Z6754 u28 28),Z2657,Z2657⟩,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z940,(R (R Z4797 u76 76) u90 90),Z940,Z940⟩,⟨(R (R Z1950 u46 46) u54 54),Z5514,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2662 u116 116),Z6779,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5065 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z5623,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7084,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4371,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5205 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u100 Z2270 100),Z5799,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7409 u52 52) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4598,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1741 100),(R Z5334 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2448,Z6246,Z2448,Z2448⟩,⟨Z3612,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1046 u53 53),(R Z4830 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1987 7),Z5545,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6841 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z296,Z4219,Z296,Z296⟩,⟨Z1228,(R (R Z5085 u84 84) u90 90),Z1228,Z1228⟩,⟨Z2164,Z5642,Z2164,Z2164⟩,⟨(R u121 Z2961 121),Z7167,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z515,Z4397,Z515,Z515⟩,⟨(R u91 Z1584 91),Z5239,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2322,Z5827,Z2322,Z2322⟩,⟨Z3373,(R (R Z7484 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z749 71),Z4646,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1782,(R Z5364 u90 90),Z1782,Z1782⟩,⟨Z2487,Z6390,Z2487,Z2487⟩,⟨Z3665,(R (R (R Z7761 u28 28) u52 52) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3985 u76 76) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1099 u54 54),(R Z4866 u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2030,Z5566,Z2030,Z2030⟩,⟨Z2842,Z6926,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z333 71),(R Z4263 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u30 Z1305 30),(R Z5121 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2212,Z5738,Z2212,Z2212⟩,⟨(R u121 Z3047 121),(R Z7254 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z561,Z4431,Z561,Z561⟩,⟨(R u30 Z1620 30),Z5270,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5855,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3434,Z7532,Z3434,Z3434⟩⟩,⟨⟨(R Z809 u76 76),Z4730,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1851 100),(R Z5382 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6554 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3719,(R (R Z7832 u52 52) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4026 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R Z4887 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2069 100),Z5603,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u117 Z2864 117),Z7028,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4290 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1391 91),(R Z5166 u84 84),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2238,Z5771,Z2238,Z2238⟩,⟨(R Z3120 u128 128),Z7340,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u78 Z680 78),Z4462,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1694 65),Z5291,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2428,Z6038,Z2428,Z2428⟩,⟨Z3524,Z7565,Z3524,Z3524⟩⟩,⟨⟨Z875,(R Z4777 u76 76),Z875,Z875⟩,⟨Z1899,(R Z5401 u90 90),Z1899,Z1899⟩,⟨Z2611,Z6734,Z2611,Z2611⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z961 91),(R Z4816 u76 76),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1957,Z5519,Z1957,Z1957⟩,⟨(R u117 Z2746 117),Z6788,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4168 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1195,(R Z5070 u84 84),Z1195,Z1195⟩,⟨(R u121 Z2125 121),Z5627,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2941 57),Z7096,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z443,Z4382,Z443,Z443⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5224,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u100 Z2276 100),Z5805,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3319,(R (R Z7421 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z720 7),Z4610,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1749 100),(R Z5339 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2452,(R (R Z6286 u52 52) u116 116),Z2452,Z2452⟩,⟨Z3620,Z7700,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨(R u117 Z1056 117),(R Z4835 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1996 7),Z5550,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z6867 u52 52) u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4229,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1232,(R Z5104 u84 84),Z1232,Z1232⟩,⟨Z2183,Z5650,Z2183,Z2183⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7197,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u91 Z531 91),Z4403,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1589,Z5244,Z1589,Z1589⟩,⟨Z2330,Z5837,Z2330,Z2330⟩,⟨Z3382,Z7495,Z3382,Z3382⟩⟩,⟨⟨Z776,Z4656,Z776,Z776⟩,⟨(R Z1790 u36 36),(R Z5368 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2501 u128 128),Z6450,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3675,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3994 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,(R Z4870 u76 76),Z1112,Z1112⟩,⟨Z2045,Z5571,Z2045,Z2045⟩,⟨Z2850,Z6946,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z337 7),(R Z4272 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1370 91),(R Z5142 u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2219,Z5745,Z2219,Z2219⟩,⟨(R u121 (R u91 Z3057 91) 121),(R (R Z7276 u52 52) u116 116),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z599,Z4436,Z599,Z599⟩,⟨Z1640,Z5275,Z1640,Z1640⟩,⟨(R u126 Z2391 126),Z5862,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3447,Z7538,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4754 u76 76) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1859 100),(R Z5387 u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6638,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3735,(R (R Z7844 u52 52) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z158,(R Z4038 u76 76),Z158,Z158⟩,⟨(R u7 Z1146 7),(R Z4893 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2074 100),Z5609,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2869,(R Z7043 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z369 71),(R Z4295 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5178 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2242,Z5776,Z2242,Z2242⟩,⟨(R u126 Z3207 126),Z7365,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u78 Z687 78),Z4468,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1701 65),Z5298,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2432,(R Z6062 u28 28),Z2432,Z2432⟩,⟨Z3534,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3534,Z3534⟩⟩,⟨⟨Z897,(R Z4782 u76 76),Z897,Z897⟩,⟨(R u117 Z1909 117),(R Z5406 u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2632,Z6741,Z2632,Z2632⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,(R Z4820 u76 76),Z976,Z976⟩,⟨Z1971,Z5535,Z1971,Z1971⟩,⟨(R u117 Z2757 117),(R Z6796 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z286,(R Z4192 u90 90),Z286,Z286⟩,⟨Z1203,(R (R Z5075 u84 84) u90 90),Z1203,Z1203⟩,⟨Z2136,Z5632,Z2136,Z2136⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7133 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z462 u14 14),Z4389,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1569,Z5228,Z1569,Z1569⟩,⟨(R u100 Z2285 100),Z5815,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3337,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z733 71),Z4627,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1753 100),(R Z5344 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2463,(R (R Z6342 u52 52) u116 116),Z2463,Z2463⟩,⟨Z3642,Z7727,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1070,(R Z4854 u76 76),Z1070,Z1070⟩,⟨(R u71 Z2012 71),Z5554,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2815 126),Z6878,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4243,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1245 57),(R Z5109 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2188,Z5710,Z2188,Z2188⟩,⟨(R u57 Z3019 57),Z7210,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z547,Z4415,Z547,Z547⟩,⟨Z1594,Z5260,Z1594,Z1594⟩,⟨Z2339,Z5842,Z2339,Z2339⟩,⟨Z3388,Z7500,Z3388,Z3388⟩⟩,⟨⟨(R Z782 u14 14),Z4670,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u100 Z1797 100),(R Z5373 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2507,Z6502,Z2507,Z2507⟩,⟨Z3696,(R (R Z7792 u52 52) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z87,(R Z4000 u76 76),Z87,Z87⟩,⟨Z1121,(R Z4876 u76 76),Z1121,Z1121⟩,⟨(R Z2055 u36 36),Z5576,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u117 Z2854 117),Z6966,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4278 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1376 91),(R Z5150 u84 84),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2225,Z5754,Z2225,Z2225⟩,⟨Z3071,(R (R Z7285 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z628 78),Z4442,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5280,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2402,Z5970,Z2402,Z2402⟩,⟨Z3472,Z7554,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4766 u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5391 u90 90),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6682 u52 52) u116 116),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3750,(R (R Z7852 u52 52) u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4046 u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u71 Z1161 71),(R Z4902 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z5614,Z2083,Z2083⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7051 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4305 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,(R Z5195 u90 90),Z1485,Z1485⟩,⟨Z2248,Z5786,Z2248,Z2248⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7393 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4554,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1712,Z5305,Z1712,Z1712⟩,⟨Z2437,Z6126,Z2437,Z2437⟩,⟨Z3564,Z7623,Z3564,Z3564⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4788 u76 76) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,(R Z5411 u90 90),Z1924,Z1924⟩,⟨Z2652,(R (R Z6746 u52 52) u116 116),Z2652,Z2652⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4825 u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1977,Z5541,Z1977,Z1977⟩,⟨(R (R u117 Z2766 117) u125 125),Z6815,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u78 Z290 78),Z4203,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1217,(R (R Z5080 u84 84) u90 90),Z1217,Z1217⟩,⟨(R (R Z2157 u46 46) u58 58),Z5637,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2953 121),(R (R Z7156 u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z493,Z4393,Z493,Z493⟩,⟨(R u91 Z1580 91),Z5234,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5820,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,Z7479,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z742 71),Z4640,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,(R Z5349 u90 90),Z1758,Z1758⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6362 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3649,(R Z7750 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3955,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 Z1081 30),(R Z4861 u76 76),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2019 71),Z5561,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2830,(R (R Z6883 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z329 71),(R Z4259 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R Z5117 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z5716,Z2198,Z2198⟩,⟨(R u57 Z3030 57),(R (R Z7236 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z553,Z4426,Z553,Z553⟩,⟨Z1603,Z5266,Z1603,Z1603⟩,⟨(R Z2346 u125 125),Z5850,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3422,Z7516,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z798 78),Z4702,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u100 Z1845 100),(R Z5377 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2535 121),(R (R Z6526 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3712,Z7827,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4015 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u94 94),(R Z4882 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2062 100),Z5598,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2859,(R (R Z6980 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z361 71),(R Z4284 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1384 91),(R Z5158 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2233,Z5760,Z2233,Z2233⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7292 u52 52) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4450,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u1 Z1666 1),Z5286,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2411,Z5994,Z2411,Z2411⟩,⟨Z3503,Z7558,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z853 65),(R Z4771 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z5396 u90 90),Z1871,Z1871⟩,⟨Z2605,(R (R Z6702 u52 52) u116 116),Z2605,Z2605⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4127 u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5060 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z5618,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2920,Z7078,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z421 65),(R Z4309 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5200 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2255,Z5793,Z2255,Z2255⟩,⟨Z3257,Z7404,Z3257,Z3257⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4583,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1732,(R Z5330 u90 90),Z1732,Z1732⟩,⟨Z2441,Z6178,Z2441,Z2441⟩,⟨Z3608,Z7631,Z3608,Z3608⟩⟩,⟨⟨Z917,(R (R Z4792 u76 76) u90 90),Z917,Z917⟩,⟨Z1937,Z5510,Z1937,Z1937⟩,⟨Z2658,Z6759,Z2658,Z2658⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z941 u27 27),(R (R Z4798 u76 76) u90 90),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1951,Z5515,Z1951,Z1951⟩,⟨(R Z2663 u116 116),Z6780,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R Z5066 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z5624,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7086,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4372,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5206 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2271,Z5800,Z2271,Z2271⟩,⟨(R Z3263 u125 125),Z7410,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z714 7),Z4599,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,(R Z5335 u90 90),Z1743,Z1743⟩,⟨Z2449,Z6250,Z2449,Z2449⟩,⟨Z3613,(R (R Z7680 u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,(R Z4831 u76 76),Z1051,Z1051⟩,⟨(R u7 Z1990 7),Z5546,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6844 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4223,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),(R (R Z5086 u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2171,Z5644,Z2171,Z2171⟩,⟨(R u121 Z2962 121),(R (R Z7168 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4398,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1585 91),Z5240,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2323,Z5829,Z2323,Z2323⟩,⟨Z3375,(R (R Z7488 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z751 71),Z4650,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u36 36),(R Z5365 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2489,(R (R Z6394 u52 52) u116 116),Z2489,Z2489⟩,⟨Z3671,(R Z7763 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3986 u76 76) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,(R Z4867 u76 76),Z1103,Z1103⟩,⟨Z2032,Z5567,Z2032,Z2032⟩,⟨Z2843,Z6932,Z2843,Z2843⟩⟩,⟨⟨Z334,(R Z4264 u90 90),Z334,Z334⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5124 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2215,Z5741,Z2215,Z2215⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z564,Z4432,Z564,Z564⟩,⟨(R (R Z1631 u28 28) u64 64),Z5271,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2386 126),Z5856,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,Z7533,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),Z4732,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1853 100),(R Z5383 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2547 121),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3721,(R (R Z7835 u52 52) u116 116),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4027 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R Z4888 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2070,Z5606,Z2070,Z2070⟩,⟨(R u117 Z2865 117),(R (R Z7029 u52 52) u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4291 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1392 91),(R Z5171 u84 84),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2239,Z5772,Z2239,Z2239⟩,⟨(R (R Z3123 u116 116) u128 128),Z7348,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z682 78),Z4463,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1695 65),Z5292,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2429,Z6046,Z2429,Z2429⟩,⟨Z3527,(R (R Z7566 u52 52) u116 116),Z3527,Z3527⟩⟩,⟨⟨Z877,(R Z4778 u76 76),Z877,Z877⟩,⟨(R u117 Z1900 117),(R Z5402 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2612 u116 116),Z6735,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R Z4817 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1959,Z5520,Z1959,Z1959⟩,⟨(R u117 Z2749 117),Z6789,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4182 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1197,(R Z5071 u84 84),Z1197,Z1197⟩,⟨(R u121 Z2126 121),Z5629,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2945 57),(R (R Z7105 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z454,Z4383,Z454,Z454⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5225,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u100 Z2279 100),Z5806,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3321,Z7439,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z722 7),Z4614,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1750 100),(R Z5341 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2453,Z6294,Z2453,Z2453⟩,⟨Z3632,Z7715,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1058 117),(R Z4836 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1997 7),Z5551,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2809 126),Z6874,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4230,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1233 u84 84),(R Z5105 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2185,Z5651,Z2185,Z2185⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7198,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u91 Z535 91),Z4410,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1590 91),Z5245,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2332,Z5838,Z2332,Z2332⟩,⟨Z3384,Z7496,Z3384,Z3384⟩⟩,⟨⟨Z777,Z4662,Z777,Z777⟩,⟨(R u100 Z1792 100),(R Z5370 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2503 u128 128),Z6478,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3677,(R (R Z7774 u52 52) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3995 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z4873 u76 76),Z1114,Z1114⟩,⟨Z2050,Z5572,Z2050,Z2050⟩,⟨(R Z2851 u53 53),Z6950,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4273 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1372 91),(R Z5147 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2220,Z5746,Z2220,Z2220⟩,⟨(R u121 Z3058 121),(R (R Z7281 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4438,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1649,Z5276,Z1649,Z1649⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5867,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3469,(R (R Z7544 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4755 u76 76) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1862 100),(R Z5388 u90 90),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2560,(R (R Z6646 u52 52) u116 116),Z2560,Z2560⟩,⟨Z3737,(R (R Z7846 u52 52) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z162,(R Z4042 u76 76),Z162,Z162⟩,⟨(R u7 Z1148 7),(R Z4896 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2075 100),Z5610,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2876,Z7048,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z370 71),(R Z4302 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1447,(R Z5181 u84 84),Z1447,Z1447⟩,⟨Z2243,Z5777,Z2243,Z2243⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z7375 u52 52) u116 116),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u78 Z689 78),Z4523,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1703 65),Z5300,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2433,(R (R Z6094 u52 52) u116 116),Z2433,Z2433⟩,⟨Z3545,(R (R Z7603 u52 52) u116 116),Z3545,Z3545⟩⟩,⟨⟨Z909,(R Z4783 u76 76),Z909,Z909⟩,⟨(R u117 Z1911 117),(R Z5407 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2634 u52 52),Z6743,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R Z4821 u76 76),Z982,Z982⟩,⟨Z1974,Z5536,Z1974,Z1974⟩,⟨(R u117 Z2758 117),Z6798,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u78 Z287 78),Z4198,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1207,(R (R Z5077 u84 84) u90 90),Z1207,Z1207⟩,⟨Z2140,Z5633,Z2140,Z2140⟩,⟨(R u121 Z2949 121),(R Z7134 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4390,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1574 u27 27),Z5229,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2291 u76 76),Z5816,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3341,Z7456,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z736 71),Z4630,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1754 100),(R Z5345 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2472,Z6350,Z2472,Z2472⟩,⟨Z3644,(R (R Z7732 u52 52) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z4857 u76 76),Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z5556,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2816 126),(R (R Z6879 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4247,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5112 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2189,Z5712,Z2189,Z2189⟩,⟨(R u57 Z3020 57),(R (R Z7213 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z548,Z4416,Z548,Z548⟩,⟨Z1595,Z5261,Z1595,Z1595⟩,⟨(R Z2342 u125 125),Z5844,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3390,Z7501,Z3390,Z3390⟩⟩,⟨⟨(R u78 Z787 78),Z4675,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u100 Z1799 100),(R Z5374 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z2509 57),Z6506,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3707,(R (R Z7801 u52 52) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,(R Z4010 u76 76),Z88,Z88⟩,⟨(R Z1123 u94 94),(R Z4877 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2057 100),Z5579,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u117 Z2855 117),Z6976,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4279 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1377 91),(R Z5151 u84 84),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2226,Z5755,Z2226,Z2226⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7287,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),Z4443,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5282,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2404,Z5974,Z2404,Z2404⟩,⟨Z3498,(R (R Z7555 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4767 u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5392 u90 90),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6690,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4122 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R Z4903 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z5615,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7068,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4306 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,(R Z5197 u90 90),Z1487,Z1487⟩,⟨Z2249,Z5788,Z2249,Z2249⟩,⟨(R (R Z3233 u61 61) u64 64),Z7398,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4562,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1718,Z5306,Z1718,Z1718⟩,⟨Z2438,(R Z6130 u28 28),Z2438,Z2438⟩,⟨Z3568,(R (R Z7625 u52 52) u116 116),Z3568,Z3568⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4789 u76 76) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1925,(R Z5415 u90 90),Z1925,Z1925⟩,⟨Z2655,Z6749,Z2655,Z2655⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4827 u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z5542,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z6816 u52 52) u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u78 Z291 78),Z4211,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1222,(R (R Z5081 u84 84) u90 90),Z1222,Z1222⟩,⟨(R (R Z2159 u46 46) u58 58),Z5638,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z7163,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z497,Z4394,Z497,Z497⟩,⟨Z1581,Z5236,Z1581,Z1581⟩,⟨(R (R Z2319 u46 46) u61 61),Z5821,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3355,Z7480,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),Z4642,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,(R Z5350 u90 90),Z1763,Z1763⟩,⟨(R (R Z2480 u46 46) u64 64),Z6366,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3651,(R Z7751 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3967,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R Z4862 u76 76),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z5563,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2831,(R (R Z6899 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z330 71),(R Z4260 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),(R Z5118 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2204,Z5718,Z2204,Z2204⟩,⟨(R u57 Z3032 57),Z7243,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z555,Z4427,Z555,Z555⟩,⟨Z1606,Z5267,Z1606,Z1606⟩,⟨(R u126 Z2377 126),Z5851,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,Z7517,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z799 78),Z4703,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1846 100),(R Z5379 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6538 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3713,(R (R Z7828 u52 52) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4018 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u94 94),(R Z4883 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2064,Z5599,Z2064,Z2064⟩,⟨Z2860,Z6987,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z362 71),(R Z4286 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1388 91),(R Z5159 u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2234,Z5767,Z2234,Z2234⟩,⟨Z3107,Z7295,Z3107,Z3107⟩⟩,⟨⟨Z644,Z4451,Z644,Z644⟩,⟨(R u1 Z1672 1),Z5287,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2413,Z5998,Z2413,Z2413⟩,⟨Z3505,(R (R Z7559 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z854 65),(R Z4773 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z5397 u90 90),Z1893,Z1893⟩,⟨(R Z2607 u116 116),(R (R Z6710 u52 52) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4133 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5062 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),Z5619,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7079,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4310 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5201 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2258,Z5794,Z2258,Z2258⟩,⟨(R (R Z3258 u125 125) u128 128),Z7405,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z705,Z4586,Z705,Z705⟩,⟨(R Z1734 u36 36),(R Z5331 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2443,(R Z6194 u28 28),Z2443,Z2443⟩,⟨Z3609,(R (R Z7632 u52 52) u116 116),Z3609,Z3609⟩⟩,⟨⟨Z921,(R (R Z4793 u76 76) u90 90),Z921,Z921⟩,⟨(R (R Z1945 u46 46) u54 54),Z5511,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2659,Z6760,Z2659,Z2659⟩,Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32870 ok32870)
