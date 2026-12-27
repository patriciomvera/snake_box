import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s40713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 57349) (lf 57349)) (node (lf 1008894837821505688) (lf 126454038577176) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8486466157489704943750) (lf 963882476215304244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603336999258325028) (lf 8191291192222633558024) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 221195) (lf 3244369) (lf 221195) (lf 221195)) (node (lf 10920940888539839889416) (lf 954848888547098652) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5302214727) (lf 1008918473160097846) (lf 5302214727) (lf 5302214727)) (node (lf 1117024664621465828) (lf 8781695096670051434518) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1812127763) (lf 3408249) (lf 1812127763) (lf 1812127763)) (node (lf 62125695639569) (lf 981886979388424232) (lf 62125695639569) (lf 62125695639569)) (node (lf 186922681532436) (lf 126458065109076) (lf 186922681532436) (lf 186922681532436)) (node (lf 1657386792662138960) (lf 1044942878038360132) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12416393367) (lf 15436144742) (lf 12416393367) (lf 12416393367)) (node (lf 140200551866527) (lf 112161729380396) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690001999) (lf 8265123247394833252438) (lf 53332690001999) (lf 53332690001999)) (lf 17114718431))) (node (node (node (lf 1204359) (lf 3326251) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 8412679151501408124952) (lf 15235113123) (lf 15235113123)) (node (lf 1908945) (lf 1117010363385823284) (lf 1908945) (lf 1908945)) (node (lf 108203214782563847118798918) (lf 8781316788803793485836) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 774704907479523460) (lf 3473755) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 837765199746654370) (lf 119857237147676) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8781650092566125297862) (lf 1144040757645852726) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 129207784521898) (lf 891813892027105312) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 46732801187861) (lf 1105931) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 1117004865827602472) (lf 3557187619) (lf 3557187619)) (node (lf 16577716439) (lf 128657491050586) (lf 16577716439) (lf 16577716439)) (node (lf 974931) (lf 8781650092559614853200) (lf 974931) (lf 974931))) (node (node (lf 2214830107) (lf 1053959967663112203) (lf 2214830107) (lf 2214830107)) (node (lf 15235326147) (lf 9371909854331165917228) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612319) (lf 9150593986731289870426) (lf 140202699612319) (lf 140202699612319)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 3522871) (lf 4630814725) (lf 4630814725)) (node (lf 125355869642914) (lf 9150638986443679940632) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410282221763) (lf 1080989262411497524) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805726941351) (lf 1044936278015803404) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302663) (lf 3457381) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 8265123215508996046876) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948557) (lf 8265060181606887161914) (lf 16174948557) (lf 16174948557)) (node (lf 110621361578709332567834670) (lf 828755801064947750) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 47830836387863) (lf 11543085067) (lf 47830836387863) (lf 47830836387863)) (node (lf 16644513944) (lf 1144034160575987752) (lf 16644513944) (lf 16644513944)) (node (lf 1843415) (lf 136354877866086) (lf 1843415) (lf 1843415)) (lf 8121147479)) (node (node (lf 4228128799) (lf 954846689523728408) (lf 4228128799) (lf 4228128799)) (node (lf 11953940565911115702276) (lf 9150666019036560490540) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15101321377) (lf 9372026978707803340900) (lf 15101321377) (lf 15101321377)) (lf 3326217))) (node (node (node (lf 581639) (lf 3227975) (lf 581639) (lf 581639)) (node (lf 95668720124038) (lf 8412490002516081475612) (lf 95668720124038) (lf 95668720124038)) (node (lf 1495239061920104460) (lf 963872580610506806) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 66528037642341) (lf 828750302432985110) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5436088337) (lf 3260783) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 1144008871808172072) (lf 7449468967) (lf 7449468967)) (node (lf 6107586579) (lf 9371981919621785370682) (lf 6107586579) (lf 6107586579)) (node (lf 131407411994799) (lf 999900283755282474) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1253401) (lf 12483354682) (lf 1253401) (lf 1253401)) (node (lf 483373) (lf 11543150636) (lf 483373) (lf 483373)) (node (lf 50033349713947) (lf 9150666036628746534988) (lf 50033349713947) (lf 50033349713947)) (lf 206716307161192)) (node (node (lf 53328528793625) (lf 1026904284635496472) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377182341) (lf 981886979388424244) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181459523) (lf 8559964864919107715080) (lf 7181459523) (lf 7181459523)) (lf 3162391)))) (node (node (node (node (lf 548869) (lf 3309861) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 139648178307096) (lf 1335331) (lf 1335331)) (node (lf 13356277897) (lf 1117004865827602484) (lf 13356277897) (lf 13356277897)) (node (lf 128108474179749) (lf 6051198665889813790732) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 42334217805837) (lf 3375445) (lf 42334217805837) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 102265050841116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 1008923970718318646) (lf 7449731143) (lf 7449731143)) (node (lf 1630363545429098570) (lf 101166075904026) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161191059) (lf 3506553) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795094032) (lf 13690830888) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 117112082825364) (lf 139652204838996) (lf 117112082825364) (lf 117112082825364)) (node (lf 16175194345) (lf 1071965575314260038) (lf 16175194345) (lf 16175194345))) (node (node (lf 12416393365) (lf 15704342539) (lf 12416393365) (lf 12416393365)) (node (lf 1144019321196232862) (lf 123156845821996) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364451415) (lf 9150566962934502342742) (lf 69825364451415) (lf 69825364451415)) (lf 140204310388927))) (node (node (node (lf 1597587) (lf 3260721) (lf 1597587) (lf 1597587)) (node (lf 55528357404707) (lf 9150548914451132366872) (lf 55528357404707) (lf 55528357404707)) (node (lf 1044949476048404616) (lf 1035947767908483124) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 128108608643271) (lf 855760899175301132) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385041) (lf 3277151) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 128653330300956) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1144050653250650166) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929871) (lf 1044936279357980704) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 117108525670547) (lf 963853888912556039) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 1035944469373550632) (lf 12550824083) (lf 12550824083)) (node (lf 16577650839) (lf 125359358771296) (lf 16577650839) (lf 16577650839)) (lf 679987)) (node (node (lf 2214830101) (lf 1144034160575987723) (lf 2214830101) (lf 2214830101)) (node (lf 14161633475) (lf 8634058105779951190060) (lf 14161633475) (lf 14161633475)) (node (lf 8265145767599913156766) (lf 8486529217773582450784) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 3211583) (lf 13221568645) (lf 13221568645)) (node (lf 125355869642884) (lf 85765396955164) (lf 125355869642884) (lf 125355869642884)) (node (lf 129207314768067) (lf 1080990361923141684) (lf 129207314768067) (lf 129207314768067)) (node (lf 9076870068535266394278) (lf 828750302298767380) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695903) (lf 3408231) (lf 1695903) (lf 1695903)) (node (lf 96768634470540) (lf 8486511165991677591580) (lf 96768634470540) (lf 96768634470540)) (node (lf 16175079633) (lf 8265105217603160948794) (lf 16175079633) (lf 16175079633)) (node (lf 110621361574202983892762670) (lf 882806693175001126) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 47832447049751) (lf 112159246352436) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 1144037459110920232) (lf 1531963) (lf 1531963)) (node (lf 16711868569) (lf 139653681234026) (lf 16711868569) (lf 16711868569)) (lf 8523800631)) (node (node (lf 6375596059) (lf 1026904284635398168) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 116553870131252) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843409) (lf 9150666050922397696102) (lf 1843409) (lf 1843409)) (lf 3260685))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 9371720694350722990108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1116994970222805046) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282196226605860044900) (lf 828753600967917590) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11879456909) (lf 3375473) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 123151745187880) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 119860458373196) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 999900284157935664) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143619751945) (lf 13690830859) (lf 18143619751945) (lf 18143619751945)) (node (lf 368669) (lf 1008900880973856812) (lf 368669) (lf 368669)) (node (lf 1558295504352788506) (lf 9150548947436481200212) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 2040041)) (node (node (lf 10625473221738958618640) (lf 10200989720) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12027664488512300269574) (lf 1080966172666970164) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15369789603) (lf 828753600028393480) (lf 15369789603) (lf 15369789603)) (lf 3293463)))) (node (node (node (node (lf 286739) (lf 3260711) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 8633995044390051610648) (lf 11208532131) (lf 11208532131)) (node (lf 1908935) (lf 1053958868151468084) (lf 1908935) (lf 1908935)) (node (lf 125909249589412) (lf 828743704692031500) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 81000834017453136398098442) (lf 3490133) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129204361732267) (lf 8043618171436002656284) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966989007) (lf 1144031961552699446) (lf 14966989007) (lf 14966989007)) (node (lf 13355938164155175485482) (lf 104465953177626) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 131953275027628) (lf 15033172008) (lf 131953275027628) (lf 131953275027628)) (node (lf 65426780905495) (lf 126458199326806) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175194289) (lf 1044949475108126800) (lf 16175194289) (lf 16175194289))) (node (node (lf 12416393353) (lf 16643981323) (lf 12416393353) (lf 12416393353)) (node (lf 4765294659) (lf 131952938975276) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195735) (lf 9150593984532266614870) (lf 123710025195735) (lf 123710025195735)) (lf 2089209))) (node (node (node (lf 872488965) (lf 3391797) (lf 872488965) (lf 872488965)) (node (lf 55528894308389) (lf 8486484142194890063896) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979607107) (lf 1144034160575987764) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407277777063) (lf 1071933684510310412) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385055) (lf 3408225) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 8043735265026314502172) (lf 3020251173) (lf 3020251173)) (node (lf 12396716465226540220432) (lf 119859250413626) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856897071) (lf 828759099465662500) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 702645114753925252) (lf 10469212171) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1387137825643986964) (lf 1008923970718318632) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976533143) (lf 136354475212896) (lf 122609976533143) (lf 122609976533143)) (lf 2023603)) (node (node (lf 87971467526284) (lf 702645108377616408) (lf 87971467526284) (lf 87971467526284)) (node (lf 55530505150531) (lf 8412724198492798189612) (lf 55530505150531) (lf 55530505150531)) (node (lf 9371950412022486253726) (lf 9150639026026098540640) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (node (lf 56628540137507) (lf 1080949679992406044) (lf 56628540137507) (lf 56628540137507)) (node (lf 1053962173263995074) (lf 1117021358502264884) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9076870067985174806694) (lf 855785094202769428) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140957193) (lf 3342697) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 8855464061865049227292) (lf 3288719403) (lf 3288719403)) (node (lf 8855446076609906966672) (lf 8265123232001670463546) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192090799) (lf 999900283486847014) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 87421443301523) (lf 126452897726516) (lf 87421443301523) (lf 87421443301523)) (node (lf 11584834533905444192282) (lf 1053968763756265512) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1745049) (lf 8265105227498765598796) (lf 1745049) (lf 1745049)) (lf 17114800375)) (node (node (lf 10805829783) (lf 7895981166252251250712) (lf 10805829783) (lf 10805829783)) (node (lf 15369609413) (lf 125351036895284) (lf 15369609413) (lf 15369609413)) (node (lf 1859683) (lf 9372063010803357253738) (lf 1859683) (lf 1859683)) (lf 3211535))) (node (node (node (lf 9739988966106397196292) (lf 3342667) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26940786663433) (lf 963856087936040988) (lf 26940786663433) (lf 26940786663433)) (node (lf 114362968260748) (lf 14630469686) (lf 114362968260748) (lf 114362968260748)) (node (lf 132506789404901) (lf 882806692101259286) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14026940553) (lf 3482023) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 136347495333928) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 128656551526476) (lf 14698569923) (lf 14698569923)) (node (lf 9372026984762365821102) (lf 909831590682116158) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 88520954929301) (lf 14362402902) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823216705591) (lf 1144008871808237612) (lf 69823216705591) (lf 69823216705591)) (node (lf 14899962058) (lf 8855464092651374805076) (lf 14899962058) (lf 14899962058)) (lf 69826438225983)) (node (node (lf 88521357631641) (lf 8264979098121896673304) (lf 88521357631641) (lf 88521357631641)) (node (lf 98531217821735768159698950) (lf 14630469684) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442819) (lf 882806691161735176) (lf 15772442819) (lf 15772442819)) (lf 3195163)))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 8412670144302153367576) (lf 11476983971) (lf 11476983971)) (node (lf 15638077637) (lf 981902372551442484) (lf 15638077637) (lf 15638077637)) (node (lf 61029942616135) (lf 7453151215494289850380) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95118293049477) (lf 3490135) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082649251) (lf 9371783744745506291740) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 1053965465221333046) (lf 16040714443) (lf 16040714443)) (node (lf 129207851638955) (lf 828753601639006240) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46731190542357) (lf 3441023) (lf 46731190542357) (lf 46731190542357)) (node (lf 131953275011216) (lf 16107044904) (lf 131953275011216) (lf 131953275011216)) (node (lf 14967038163) (lf 139652339056726) (lf 14967038163) (lf 14967038163)) (node (lf 132506789224625) (lf 7453367415764194721854) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 85232590957989897410068490) (lf 1053954470104891403) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 9371864818334892130348) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099727) (lf 9372062999808240975958) (lf 122610245099727) (lf 122610245099727)) (lf 2040033))) (node (node (node (lf 1409392645) (lf 3522869) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 9371954879332323426328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 1080987063388209204) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143526599) (lf 882806691430170636) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 3514795) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 8855392004271011168284) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595533) (lf 128655343566906) (lf 132505178595533) (lf 132505178595533)) (node (lf 61030076833839) (lf 936849888569327652) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 954848892909928580) (lf 327691) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503578646) (lf 1008926169741606952) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101255893) (lf 131956697071716) (lf 15101255893) (lf 15101255893)) (lf 135255098540210)) (node (node (lf 87971467526284) (lf 8412417942723020161048) (lf 87971467526284) (lf 87971467526284)) (node (lf 55531042021381) (lf 8855464070661142249516) (lf 55531042021381) (lf 55531042021381)) (node (lf 193520556818464) (lf 9150621013826612281444) (lf 193520556818464) (lf 193520556818464)) (lf 3211529))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 7822194192156302082076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 1144050653250650164) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731273498665) (lf 1044936278552674324) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 2214731785) (lf 3457387) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 1008900880973791272) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 8486529196882861523002) (lf 5704933395) (lf 5704933395)) (node (lf 140203907735759) (lf 8191246172719034187814) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7895918115861830975622) (lf 442375) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12752216234) (lf 1144042956669141032) (lf 12752216234) (lf 12752216234)) (node (lf 2039961) (lf 8855464088253328293964) (lf 2039961) (lf 2039961)) (lf 17114783959)) (node (node (lf 14966579351) (lf 10200973336) (lf 14966579351) (lf 14966579351)) (node (lf 15369543813) (lf 136347495350324) (lf 15369543813) (lf 15369543813)) (node (lf 6778806307) (lf 8191020976244990836744) (lf 6778806307) (lf 6778806307)) (lf 3326223))) (node (node (node (lf 9731907717) (lf 3457357) (lf 9731907717) (lf 9731907717)) (node (lf 57727649128485) (lf 1080949679992504348) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465227) (lf 15704342582) (lf 5436465227) (lf 5436465227)) (node (lf 16175145191) (lf 1044936278686892054) (lf 16175145191) (lf 16175145191))) (node (node (lf 7674638256168252833928) (lf 3424627) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 123151745204264) (lf 1450033) (lf 1450033)) (node (lf 186922681647172) (lf 117661971955796) (lf 186922681647172) (lf 186922681647172)) (node (lf 62129856913489) (lf 1071961177267748926) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101715631349911) (lf 15033491552) (lf 101715631349911) (lf 101715631349911)) (node (lf 11732696719070832476190) (lf 102266124582956) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332690034775) (lf 9150621005030519259220) (lf 53332690034775) (lf 53332690034775)) (lf 1720444884026638398)) (node (node (lf 123705863938193) (lf 117657945423896) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503843527) (lf 15704342580) (lf 15503843527) (lf 15503843527)) (node (lf 55531981545509) (lf 999900281473581064) (lf 55531981545509) (lf 55531981545509)) (lf 3326235))))) (node (node (node (node (node (lf 90117) (lf 3326241) (lf 90117) (lf 90117)) (node (lf 1008894837821505680) (lf 128653061865496) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14027382981) (lf 981896874993221684) (lf 14027382981) (lf 14027382981)) (node (lf 1603338648727093284) (lf 5534689831825006821388) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 352267) (lf 3260753) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 1008892084880850972) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1117004865827602486) (lf 6375989323) (lf 6375989323)) (node (lf 1925227) (lf 747685501624123418) (lf 1925227) (lf 1925227))) (node (node (lf 5570224147) (lf 3424633) (lf 5570224147) (lf 5570224147)) (node (lf 11215841098488869093392) (lf 1008908577555300392) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916693) (lf 128657088397396) (lf 14295916693) (lf 14295916693)) (node (lf 1657386792662138928) (lf 1071964475802632260) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 88520954912905) (lf 15435874315) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015844126878) (lf 116559775957036) (lf 105015844126878) (lf 105015844126878)) (node (lf 69825498701911) (lf 8412697199984778100822) (lf 69825498701911) (lf 69825498701911)) (lf 17114718399))) (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 8486466127796380549144) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712265) (lf 1144031961552699444) (lf 1712265) (lf 1712265)) (node (lf 108203214782563847118798886) (lf 675616911664529420) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918820095555379332) (lf 3490139) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1053937981860438178) (lf 123155772080156) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1712209) (lf 1080992560946430006) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 909828290536620064) (lf 1957999) (lf 1957999))) (node (node (lf 83417800140907063963435012) (lf 10200743943) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 1144026463994478632) (lf 3959873587) (lf 3959873587)) (node (lf 14967038103) (lf 131956025983066) (lf 14967038103) (lf 14967038103)) (node (lf 974899) (lf 8781695136252470034526) (lf 974899) (lf 974899))) (node (node (lf 15944730714125) (lf 1144031961552699403) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 8265123224305089069100) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579599) (lf 9371972930014716657754) (lf 140202699579599) (lf 140202699579599)) (lf 3195139))) (node (node (node (lf 9463472261) (lf 3391803) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284114751620) (lf 9150666008041444212760) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206375243971) (lf 1117018059967332404) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407143297191) (lf 828744804740546580) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433735) (lf 3506533) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 8486484144393913319452) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 8265096210403906191418) (lf 14027432081) (lf 14027432081)) (node (lf 110620845065368920025317422) (lf 828759099599880230) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832447000599) (lf 425991) (lf 47832447000599) (lf 47832447000599)) (node (lf 16644513944) (lf 1026943867054456872) (lf 16644513944) (lf 16644513944)) (node (lf 15101255833) (lf 139653412798566) (lf 15101255833) (lf 15101255833)) (lf 8121147447)) (node (node (lf 6375612447) (lf 963853888912687128) (lf 6375612447) (lf 6375612447)) (node (lf 13758931139) (lf 9372026947921477763116) (lf 13758931139) (lf 13758931139)) (node (lf 15101321425) (lf 9372063007504822370404) (lf 15101321425) (lf 15101321425)) (lf 3178765))) (node (node (node (lf 1122439) (lf 3260743) (lf 1122439) (lf 1122439)) (node (lf 1035923583015338118) (lf 8486276978811053899804) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495237412451287052) (lf 981886979388424246) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129454227497) (lf 8191075027137100775446) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5436219409) (lf 3285391) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 426024) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 9150666026733141884986) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485263) (lf 1044936280029069354) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 18143619768341) (lf 12482723851) (lf 18143619768341) (lf 18143619768341)) (node (lf 483357) (lf 954857684640104492) (lf 483357) (lf 483357)) (node (lf 1558297154224275530) (lf 9372062994310682837068) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 206716307161192)) (node (node (lf 53328528777241) (lf 1080947480969248792) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670172895966150788) (lf 1008908577555300404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023779) (lf 828750301493461000) (lf 15504023779) (lf 15504023779)) (lf 3211543)))) (node (node (node (node (lf 155659) (lf 3162407) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 7896125281440327368728) (lf 2617548835) (lf 2617548835)) (node (lf 1712327) (lf 981901273039798324) (lf 1712327) (lf 1712327)) (node (lf 127558718603460) (lf 6124985642184786214924) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 80999653353768227677749252) (lf 3391829) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 7527109337371195686940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1035945568885194806) (lf 7449862223) (lf 7449862223)) (node (lf 1630363545429098538) (lf 101166210138138) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013723795) (lf 3539321) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 14227767336) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 119861129461846) (lf 1761367) (lf 1761367)) (node (lf 132507192074449) (lf 936859785516154954) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101715631349897) (lf 16107233392) (lf 101715631349897) (lf 101715631349897)) (node (lf 139650795946142) (lf 125355869110316) (lf 139650795946142) (lf 139650795946142)) (node (lf 105785658228184424664121374) (lf 9371927891819419615318) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 140204310257855))) (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 9371909843336049639448) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 1053962166686400564) (lf 1663051) (lf 1663051)) (node (lf 128108608643239) (lf 891789696731136012) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647185) (lf 3318163) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 131951865233436) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395921) (lf 112162668904506) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856929839) (lf 1071957877122252832) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 86321931657349) (lf 963853888912556043) (lf 86321931657349) (lf 86321931657349)) (node (lf 102266595197074) (lf 1117009263874179112) (lf 102266595197074) (lf 102266595197074)) (node (lf 122609976631495) (lf 126458870415456) (lf 122609976631495) (lf 122609976631495)) (lf 1666396739890462770)) (node (node (lf 2214830093) (lf 1144037459110920203) (lf 2214830093) (lf 2214830093)) (node (lf 15235375299) (lf 8855419034664868462636) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918371161194654) (lf 9150612004428334268512) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3244351) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 10469310492) (lf 1368103) (lf 1368103)) (node (lf 981897982156300482) (lf 1117019159478976564) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8781695141208057757862) (lf 8191075026037589147668) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695919) (lf 3424615) (lf 1695919) (lf 1695919)) (node (lf 95119165653132) (lf 8634085118581622439964) (lf 95119165653132) (lf 95119165653132)) (node (lf 15101206673) (lf 8412679170193105797178) (lf 15101206673) (lf 15101206673)) (node (lf 132507192090855) (lf 891813892429758502) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84022336846697872777953286) (lf 116557292929076) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341803) (lf 1035953265466703912) (lf 4228341803) (lf 4228341803)) (node (lf 1843413) (lf 136355548954736) (lf 1843413) (lf 1843413)) (lf 7986798679)) (node (node (lf 4228112407) (lf 1116976278524985368) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 117653515976756) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101206689) (lf 9372026979807314968678) (lf 15101206689) (lf 15101206689)) (lf 3293453))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 85765531271196) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 13690830902) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960349040680) (lf 828755799991205910) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 14026940557) (lf 3408241) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 125351036878888) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 123158993305676) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762366017742) (lf 1044936280431722544) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1261025489527685140) (lf 14228185172) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1423169371576303644) (lf 1026915279751774252) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 122610245066955) (lf 8265123246295321624660) (lf 122610245066955) (lf 122610245066955)) (lf 2039993)) (node (node (lf 87046200935750735069642768) (lf 954846689523843096) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027736546106338197510) (lf 13690830900) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772475619) (lf 7305658325498614562824) (lf 15772475619) (lf 15772475619)) (lf 3326231)))) (node (node (node (node (lf 548883) (lf 3309863) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 8855355973274968883224) (lf 11476967587) (lf 11476967587)) (node (lf 1630345) (lf 1080980466318344244) (lf 1630345) (lf 1630345)) (node (lf 127558718357668) (lf 7010429357724455305228) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 95118293082253) (lf 3539285) (lf 95118293082253) (lf 95118293082253)) (node (lf 102815948431523) (lf 8264979100320919928860) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 1008926169741606966) (lf 16040730831) (lf 16040730831)) (node (lf 131407411962059) (lf 107764488110106) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 29138736029715) (lf 3359103) (lf 29138736029715) (lf 29138736029715)) (node (lf 1080961229026328720) (lf 15301640232) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104422856248672326) (lf 128657222615126) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507191877809) (lf 1071971072872398928) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6789122479188201341064) (lf 17046757502) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 5033730115) (lf 136350985551916) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195727) (lf 9371972927815693402198) (lf 123710025195727) (lf 123710025195727)) (lf 2089201))) (node (node (node (lf 1409359877) (lf 3424565) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 8855419023669752184856) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 1026943867054456884) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805324288199) (lf 828750301761896460) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647199) (lf 3440993) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 8412670146501176623132) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078771728) (lf 123157785346106) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 69826572574767) (lf 855785095276511268) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822122132367603810436) (lf 3624206347) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638307680279) (lf 1080981565829988392) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804653068439) (lf 139653010145376) (lf 135804653068439) (lf 135804653068439)) (lf 1859795)) (node (node (lf 10738704532) (lf 85772107743256) (lf 10738704532) (lf 10738704532)) (node (lf 55531042021443) (lf 8486511174787770613804) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843297) (lf 9371999954911015813216) (lf 1843297) (lf 1843297)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 1116978477548240924) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173398212802) (lf 1144042956669141044) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1908841) (lf 891813891221798932) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 3359083) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 9150666010240467468316) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 8486484160886587736122) (lf 1728595) (lf 1728595)) (node (lf 140203907735783) (lf 1044936279760633894) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118207768879251) (lf 128651921014836) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911276715) (lf 1080990361923141672) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711852185) (lf 9150548943038434689100) (lf 16711852185) (lf 16711852185)) (lf 16712130791)) (node (node (lf 12819112095) (lf 8486276976612030644248) (lf 12819112095) (lf 12819112095)) (node (lf 13758931077) (lf 126450682740788) (lf 13758931077) (lf 13758931077)) (node (lf 6913040483) (lf 9372063014101892137072) (lf 6913040483) (lf 6913040483)) (lf 3244303))) (node (node (node (lf 9740061023700435124228) (lf 3375437) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727649128487) (lf 981870486713958428) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713499443340) (lf 15033172022) (lf 112713499443340) (lf 112713499443340)) (node (lf 136904835916005) (lf 891813891356016662) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879587985) (lf 3506545) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 139646432870440) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 131955086458956) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762097385646) (lf 936853188446388286) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84122774184073) (lf 14362001419) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216672815) (lf 11543167020) (lf 69823216672815) (lf 69823216672815)) (node (lf 14698561738) (lf 9150611997831264501844) (lf 14698561738) (lf 14698561738)) (lf 1720444884563640414)) (node (node (lf 123705863954589) (lf 8486340027006813945880) (lf 123705863954589) (lf 123705863954589)) (node (lf 14430036163) (lf 15033172020) (lf 14430036163) (lf 14430036163)) (node (lf 15772442787) (lf 891813890416492552) (lf 15772442787) (lf 15772442787)) (lf 3244315)))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 8855392002071987912728) (lf 12013854883) (lf 12013854883)) (node (lf 1908933) (lf 1008923970718318644) (lf 1908933) (lf 1908933)) (node (lf 61029942616103) (lf 7674512144379207122956) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112710479093893) (lf 3359067) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204361715875) (lf 112160655638556) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972615) (lf 1080987063388209206) (lf 14966972615) (lf 14966972615)) (node (lf 130857656139978) (lf 828759099197227040) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 29138736029701) (lf 3473791) (lf 29138736029701) (lf 29138736029701)) (node (lf 1466419) (lf 16643981352) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 123159932829786) (lf 14430134471) (lf 14430134471)) (node (lf 16174948529) (lf 8560289158177139441734) (lf 16174948529) (lf 16174948529))) (node (node (lf 1286173) (lf 1144026463994478603) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 9371900847131911159852) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612375) (lf 8412724223781565628506) (lf 140202699612375) (lf 140202699612375)) (lf 1974497))) (node (node (node (lf 2483134469) (lf 3359031) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 8486529178191163850776) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 1117015860944044084) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143526567) (lf 909828289194442764) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 3375461) (lf 1302673) (lf 1302673)) (node (lf 3288702989) (lf 8043744272225569259548) (lf 3288702989) (lf 3288702989)) (node (lf 15101206735) (lf 131953878499386) (lf 15101206735) (lf 15101206735)) (node (lf 69826438324271) (lf 999900283352629284) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 954848893111279748) (lf 131948911853579) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11437512780695877238806) (lf 1035947767908483112) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1761493) (lf 136354743648356) (lf 1761493) (lf 1761493)) (lf 2023543)) (node (node (lf 1302559) (lf 8633778871607937433624) (lf 1302559) (lf 1302559)) (node (lf 11953868503918561476612) (lf 9150611975841031946284) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 193520556703776) (lf 9371981942711529554020) (lf 193520556703776) (lf 193520556703776)) (lf 3227913))) (node (node (node (lf 73735) (lf 3342661) (lf 73735) (lf 73735)) (node (lf 88859811120685952419553286) (lf 7895981168451274506268) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 12482723894) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642343) (lf 7674755343157132083220) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473609) (lf 3506539) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 1026915279751708712) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 8855464078357723643962) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735727) (lf 8560289140584953397286) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963853893275631750) (lf 1105974) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12550815914) (lf 1117024657037197352) (lf 12550815914) (lf 12550815914)) (node (lf 1117015867253227672) (lf 9150611993433217990732) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16577781975)) (node (node (lf 14966841503) (lf 918817891967991832) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 139646432886836) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 6124994647185017716744) (lf 7181492323) (lf 7181492323)) (lf 3178773))) (node (node (node (lf 10268844169) (lf 3490125) (lf 10268844169) (lf 10268844169)) (node (lf 57727112224777) (lf 1116978477548339228) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465223) (lf 16107044918) (lf 5436465223) (lf 5436465223)) (node (lf 16712016103) (lf 1071957876451164182) (lf 16712016103) (lf 16712016103))) (node (node (lf 1204243) (lf 3506547) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 136347495350312) (lf 26941189365801) (lf 26941189365801)) (node (lf 186922681647124) (lf 119860995244116) (lf 186922681647124) (lf 186922681647124)) (node (lf 62129856913457) (lf 909834889216999492) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805780631) (lf 15033171979) (lf 10805780631) (lf 10805780631)) (node (lf 11732696719070564040734) (lf 8264979109117012951084) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690034767) (lf 9371981933915436531796) (lf 53332690034767) (lf 53332690034767)) (lf 17114783983)) (node (node (lf 123705863905425) (lf 119856968712216) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503909063) (lf 16107044916) (lf 15503909063) (lf 15503909063)) (node (lf 57731139018789) (lf 1044936277747367944) (lf 57731139018789) (lf 57731139018789)) (lf 3178785))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 155653) (lf 155653)) (node (lf 1008894837821472912) (lf 131951596797976) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1630405) (lf 1008918473160097844) (lf 1630405) (lf 1630405)) (node (lf 128108474425509) (lf 666609712409772044) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 614411) (lf 3293521) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 1053928081825644572) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 1008922871206674486) (lf 7449731147) (lf 7449731147)) (node (lf 61030076801067) (lf 765699900402040858) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 1035930175722176552) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 117112149942421) (lf 131955623329876) (lf 117112149942421) (lf 117112149942421)) (node (lf 1657386792661942320) (lf 999907981276201030) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805780629) (lf 15704342535) (lf 10805780629) (lf 10805780629)) (node (lf 139650796044462) (lf 117659287601196) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332690001951) (lf 8486484176279750525014) (lf 53332690001951) (lf 53332690001951)) (lf 17114587327))) (node (node (node (lf 1597575) (lf 3211569) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 8634040080386325397528) (lf 1351717) (lf 1351717)) (node (lf 15638077577) (lf 1008926169741606964) (lf 15638077577) (lf 15638077577)) (node (lf 108203214755541699262988326) (lf 765688905285713932) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 918828891648401540) (lf 3162463) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053944578930204834) (lf 125354795368476) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 53331750412365) (lf 1117021358502264886) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856929895) (lf 936849888300892192) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 83418980732527781374738436) (lf 10201653272) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405347) (lf 963886874261880872) (lf 3691405347) (lf 3691405347)) (node (lf 16577650887) (lf 136354072559706) (lf 16577650887) (lf 16577650887)) (lf 811091)) (node (node (lf 1946378261) (lf 1035947770123173978) (lf 1946378261) (lf 1946378261)) (node (lf 14161600707) (lf 8412697176895033917484) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579551) (lf 9150666044325327929434) (lf 140202699579551) (lf 140202699579551)) (lf 3227907))) (node (node (node (lf 10000343173) (lf 3178813) (lf 10000343173) (lf 10000343173)) (node (lf 125355399856260) (lf 9372026936926361485336) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314784459) (lf 1144039658134208564) (lf 129207314784459) (lf 129207314784459)) (node (lf 135805189808295) (lf 8191029990041315360788) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695879) (lf 3539301) (lf 1695879) (lf 1695879)) (node (lf 792728653582860428) (lf 8634058096983858167836) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353741) (lf 8855392020763685584954) (lf 132506252353741) (lf 132506252353741)) (node (lf 110621361578709332567638062) (lf 7305703377987562766374) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 47830836371475) (lf 1105972) (lf 47830836371475) (lf 47830836371475)) (node (lf 16644513944) (lf 1035951066443415592) (lf 16644513944) (lf 16644513944)) (node (lf 2040023) (lf 131957099724906) (lf 2040023) (lf 2040023)) (lf 8523800679)) (node (node (lf 2080595991) (lf 981868287690604568) (lf 2080595991) (lf 2080595991)) (node (lf 14295802051) (lf 442420) (lf 14295802051) (lf 14295802051)) (node (lf 123710025113761) (lf 9150639029324633423974) (lf 123710025113761) (lf 123710025113761)) (lf 3195149))) (node (node (node (lf 1237127) (lf 3293511) (lf 1237127) (lf 1237127)) (node (lf 126455045701766) (lf 8855211860285916020764) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724082885) (lf 1008908577555300406) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500738601) (lf 8781370837496880168982) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9731940489) (lf 3309935) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 116553870114856) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 116561923440716) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485231) (lf 855785096081817648) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13745439023113) (lf 13690830855) (lf 13745439023113) (lf 13745439023113)) (node (lf 434221) (lf 963864884029063212) (lf 434221) (lf 434221)) (node (lf 1558297154224275482) (lf 8043744303011894837332) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 25233924214)) (node (node (lf 53328528777233) (lf 1116976278525083672) (lf 53328528777233) (lf 53328528777233)) (node (lf 1630279) (lf 1026922976333217844) (lf 1630279) (lf 1630279)) (node (lf 15772459235) (lf 8191075019440519381000) (lf 15772459235) (lf 15772459235)) (lf 3227927)))) (node (node (node (node (lf 286731) (lf 3211559) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 8412634115505134338072) (lf 2885984291) (lf 2885984291)) (node (lf 15638077639) (lf 1008922871206674484) (lf 15638077639) (lf 15638077639)) (node (lf 127558718603428) (lf 6272559594774731063308) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 81000833945388945089052676) (lf 3424597) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 7822257242551085383708) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 1080981565829988406) (lf 14027448523) (lf 14027448523)) (node (lf 1630363545428901930) (lf 936842186350477338) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 14362001448) (lf 132503030833297) (lf 132503030833297)) (node (lf 47834326425623) (lf 123159664394326) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192074417) (lf 999910180299456586) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805780617) (lf 16107044875) (lf 10805780617) (lf 10805780617)) (node (lf 1144019321196232862) (lf 126455380754476) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 105785658228184424395685918) (lf 8412724221582542372950) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 140203773386943))) (node (node (node (lf 873787397950718084) (lf 3326257) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 8265123213309972791320) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979623499) (lf 1080983764853276724) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726957799) (lf 909804095509053452) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 385035) (lf 3342687) (lf 385035) (lf 385035)) (node (lf 3288703019) (lf 136349911810076) (lf 3288703019) (lf 3288703019)) (node (lf 62128917192721) (lf 116560715481146) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574823) (lf 828753601907441700) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108525703317) (lf 837755296490422279) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187605) (lf 1144030862041055272) (lf 3557187605) (lf 3557187605)) (node (lf 118211661586583) (lf 128657893703776) (lf 118211661586583) (lf 118211661586583)) (lf 2023651)) (node (node (lf 1946329101) (lf 1117021359509012586) (lf 1946329101) (lf 1946329101)) (node (lf 8338874188302428700867) (lf 9150566939844758159404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371954918371161129118) (lf 9371972933313251541088) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 3277119) (lf 11074117765) (lf 11074117765)) (node (lf 56628003282983) (lf 954848888546983964) (lf 56628003282983) (lf 56628003282983)) (node (lf 1053955576194228418) (lf 1144040757645852724) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 9076843046387410583718) (lf 828753600833699860) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 927837191354318982) (lf 3457383) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 96768634421388) (lf 9150593952646429409308) (lf 96768634421388) (lf 96768634421388)) (node (lf 16174948497) (lf 8855401027962940342330) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735787) (lf 909828290939273254) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84023517438318590189256710) (lf 119855827861556) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959775259) (lf 1080989262411497512) (lf 3959775259) (lf 3959775259)) (node (lf 15101239449) (lf 139654083887216) (lf 15101239449) (lf 15101239449)) (lf 7986798647)) (node (node (lf 6375596055) (lf 774702702281457688) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 119852807667764) (lf 125908377182403) (lf 125908377182403)) (node (lf 1843361) (lf 9372063008604333998182) (lf 1843361) (lf 1843361)) (lf 3326221))) (node (node (node (lf 22541666230281) (lf 3244363) (lf 22541666230281) (lf 22541666230281)) (node (lf 22542605918217) (lf 10469408796) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362968260804) (lf 14227767350) (lf 114362968260804) (lf 114362968260804)) (node (lf 13282196226605860044840) (lf 828759098526138390) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10805715081) (lf 3441009) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 126450682724392) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 125358016593996) (lf 14430134467) (lf 14430134467)) (node (lf 9372026984762366017710) (lf 882809992917844030) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1261021641035644936) (lf 14227767307) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1564735) (lf 1035922479140732972) (lf 1564735) (lf 1564735)) (node (lf 122060489244874) (lf 9150566961834990714964) (lf 122060489244874) (lf 122060489244874)) (lf 16712016057)) (node (node (lf 10625756950164884652048) (lf 1026904284635512856) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027736550504384708614) (lf 14227767348) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15504007363) (lf 828759097586614280) (lf 15504007363) (lf 15504007363)) (lf 3490073)))) (node (node (node (node (lf 548899) (lf 3326247) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 9150503878454858579992) (lf 12013838499) (lf 12013838499)) (node (lf 15637995657) (lf 1117009263874179124) (lf 15637995657) (lf 15637995657)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455))) (node (node (lf 112710479126669) (lf 3359063) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204227498147) (lf 8486340029205837201436) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 1117012562409111606) (lf 13893198023) (lf 13893198023)) (node (lf 131407411962027) (lf 122058139484186) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46731190509587) (lf 3383707) (lf 46731190509587) (lf 46731190509587)) (node (lf 1080961229026328720) (lf 15435874344) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104422856248672278) (lf 131955757547606) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16175145169) (lf 1044957171689521246) (lf 16175145169) (lf 16175145169))) (node (node (lf 85231410240267290920763402) (lf 17046683659) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570601027) (lf 139649520484396) (lf 5570601027) (lf 5570601027)) (node (lf 123710025195679) (lf 9150666042126304673878) (lf 123710025195679) (lf 123710025195679)) (lf 2089185))) (node (node (node (lf 2483101701) (lf 3473717) (lf 2483101701) (lf 2483101701)) (node (lf 55528357404677) (lf 9150566928849641881624) (lf 55528357404677) (lf 55528357404677)) (node (lf 99740291179273090748661770) (lf 1035951066443415604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805324288167) (lf 828753600296828940) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 647215) (lf 3473761) (lf 647215) (lf 647215)) (node (lf 3020251149) (lf 8486457122796149047324) (lf 3020251149) (lf 3020251149)) (node (lf 12396716473473078755344) (lf 125356808634426) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 69826438324327) (lf 891813892295540772) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 954848893111279762) (lf 327687) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 34638307581975) (lf 1117010363385823272) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 126459138850916) (lf 135804116066455) (lf 135804116066455)) (lf 1859763)) (node (node (lf 10738704524) (lf 7526974227183351070744) (lf 10738704524) (lf 10738704524)) (node (lf 55531042086981) (lf 9150593961442522431532) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 9372063005305799114848) (lf 53332689952801) (lf 53332689952801)) (lf 3383707))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 1144000075715117084) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 1117024657037197364) (lf 1679437) (lf 1679437)) (node (lf 62129454243941) (lf 936849887495585812) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473613) (lf 3391851) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 837764092583575592) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 8412724206189379584058) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058063) (lf 1071957877524906022) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 118208171532435) (lf 139647037456436) (lf 118208171532435) (lf 118208171532435)) (node (lf 104466155454634) (lf 1117019159478976552) (lf 104466155454634) (lf 104466155454634)) (node (lf 2040033) (lf 9150593979034708475980) (lf 2040033) (lf 2040033)) (lf 16712130775)) (node (node (lf 14966595743) (lf 9371720692151699734552) (lf 14966595743) (lf 14966595743)) (node (lf 15369674949) (lf 128649974431796) (lf 15369674949) (lf 15369674949)) (node (lf 7181475939) (lf 5460866824533992112136) (lf 7181475939) (lf 7181475939)) (lf 3260687))) (node (node (node (lf 9740061028098481635332) (lf 3391821) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727112241161) (lf 1026906483658752028) (lf 57727112241161) (lf 57727112241161)) (node (lf 114362968211596) (lf 15301640246) (lf 114362968211596) (lf 114362968211596)) (node (lf 15638257893) (lf 936849887629803542) (lf 15638257893) (lf 15638257893))) (node (node (lf 14027071633) (lf 3359091) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 442408) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 136353133035596) (lf 1744981) (lf 1744981)) (node (lf 9372022478413690945710) (lf 999903583229689918) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268893333) (lf 14630838362) (lf 10268893333) (lf 10268893333)) (node (lf 69823216672799) (lf 1008900880973873196) (lf 69823216672799) (lf 69823216672799)) (node (lf 122060489244874) (lf 9371972926716181774420) (lf 122060489244874) (lf 122060489244874)) (lf 1720444884563640382)) (node (node (lf 88521223381137) (lf 112160387203096) (lf 88521223381137) (lf 88521223381137)) (node (lf 15503777987) (lf 15301640244) (lf 15503777987) (lf 15503777987)) (node (lf 8634112179769926238370) (lf 909828288926007304) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277083)))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 8043744270026546003992) (lf 15235080355) (lf 15235080355)) (node (lf 1613961) (lf 1035945568885194804) (lf 1613961) (lf 1613961)) (node (lf 57731273252903) (lf 8191020978444014092300) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552835717) (lf 3391835) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167055019) (lf 116558702215196) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714439) (lf 1117015860944044086) (lf 16040714439) (lf 16040714439)) (node (lf 130857656139946) (lf 855785095008075808) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 46732801155093) (lf 3506559) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 17046683688) (lf 3691421747) (lf 3691421747)) (node (lf 14430134423) (lf 125358956118106) (lf 14430134423) (lf 14430134423)) (node (lf 1085498367650955440) (lf 8781650087062056714310) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 18143888236565) (lf 1144030862041055243) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 8043744281021662281772) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099679) (lf 8486511200076538052698) (lf 122610245099679) (lf 122610245099679)) (lf 139654621692128))) (node (node (node (lf 4630618117) (lf 3408183) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 8634103130781108699160) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 1144037459110920244) (lf 120410416455883) (lf 120410416455883)) (node (lf 127008828350631) (lf 936849886958714892) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 3391845) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 8265105201110486532124) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948559) (lf 136351925076026) (lf 16174948559) (lf 16174948559)) (node (lf 69826438291503) (lf 1044936279626416164) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1237015) (lf 11543085063) (lf 1237015) (lf 1237015)) (node (lf 1515672) (lf 1053962166686400552) (lf 1515672) (lf 1515672)) (node (lf 16711868629) (lf 139653278580836) (lf 16711868629) (lf 16711868629)) (lf 8523817079)) (node (node (lf 2214846491) (lf 8855139800492854706200) (lf 2214846491) (lf 2214846491)) (node (lf 11953940561512599404548) (lf 8855473077860397006892) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101321425) (lf 9371999957110039068772) (lf 15101321425) (lf 15101321425)) (lf 3260681))) (node (node (node (lf 188423) (lf 3162439) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 8043555121041219354652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 918836583665713206) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454243881) (lf 747680004065935382) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5435957257) (lf 3162479) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 1080958476085461032) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 9371972912422530613306) (lf 5839151171) (lf 5839151171)) (node (lf 140203773485287) (lf 8781650069469870669862) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 963857191877664902) (lf 442379) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 104466155454634) (lf 1144046255204073512) (lf 104466155454634) (lf 104466155454634)) (node (lf 1794139) (lf 8855473095452583051340) (lf 1794139) (lf 1794139)) (lf 1144050661371723990)) (node (node (lf 999903581619609750) (lf 981868287690702872) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 117111747289221) (lf 12482723892) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913024067) (lf 828744803935240200) (lf 6913024067) (lf 6913024067)) (lf 3195157))) (node (node (node (lf 684626317392527492) (lf 3178833) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57727649128457) (lf 1144000075715215388) (lf 57727649128457) (lf 57727649128457)) (node (lf 6376005711) (lf 16643981366) (lf 6376005711) (lf 6376005711)) (node (lf 16175145189) (lf 8191291199919214952470) (lf 16175145189) (lf 16175145189))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688745) (lf 12482723880) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531270608053633044) (lf 123159530176596) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 62129856716849) (lf 936856486981271620) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101715094462601) (lf 15301927012) (lf 101715094462601) (lf 101715094462601)) (node (lf 96114251522628260181950494) (lf 8412553061706957799468) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701915) (lf 9150666041026793046100) (lf 69825498701915) (lf 69825498701915)) (lf 17114783967)) (node (node (lf 725166411895472272) (lf 123155503644696) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 127008023044291) (lf 16643981364) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603338648727339076) (lf 1071957875511640072) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3211553))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 286725) (lf 286725)) (node (lf 1008894837687255184) (lf 136349643374616) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15637995717) (lf 1080976068271767604) (lf 15637995717) (lf 15637995717)) (node (lf 125909316706469) (lf 5903624713299868942348) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155085) (lf 3342673) (lf 1155085) (lf 1155085)) (node (lf 32438747488291) (lf 1116978477548355612) (lf 32438747488291) (lf 32438747488291)) (node (lf 6375989319) (lf 1035944469373550646) (lf 6375989319) (lf 6375989319)) (node (lf 61030076604459) (lf 101165807435802) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013707411) (lf 3473785) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 1080966172666970152) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295802005) (lf 136353669906516) (lf 14295802005) (lf 14295802005)) (node (lf 1657386792259289136) (lf 1044943977549987910) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10268876937) (lf 15704580202) (lf 10268876937) (lf 10268876937)) (node (lf 139650796044446) (lf 119858310889516) (lf 139650796044446) (lf 139650796044446)) (node (lf 69825498701855) (lf 8855419057754612645974) (lf 69825498701855) (lf 69825498701855)) (lf 140204310388959))) (node (node (node (lf 1335443) (lf 3244337) (lf 1335443) (lf 1335443)) (node (lf 55528088969251) (lf 8855401009271242670104) (lf 55528088969251) (lf 55528088969251)) (node (lf 1908873) (lf 1026940568519524404) (lf 1908873) (lf 1908873)) (node (lf 131407277777123) (lf 101164465209356) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 253969) (lf 3244383) (lf 253969) (lf 253969)) (node (lf 1053944579064422562) (lf 126454307012636) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62128917192783) (lf 1117024657037197366) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574827) (lf 999900283084193824) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 86321931657363) (lf 10200743947) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550824099) (lf 981901273039798312) (lf 12550824099) (lf 12550824099)) (node (lf 14430036119) (lf 139652607492186) (lf 14430036119) (lf 14430036119)) (lf 811059)) (node (node (lf 18143888187405) (lf 1053962166686400523) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 8486484153190006341676) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161194702) (lf 9372063002007264231514) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 3309885) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284114751620) (lf 774704900767809564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416439491) (lf 1053968763756265524) (lf 120410416439491) (lf 120410416439491)) (node (lf 9076870068535266394310) (lf 101165002080276) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433759) (lf 3359079) (lf 1433759) (lf 1433759)) (node (lf 96768634470564) (lf 8855419025868775440412) (lf 96768634470564) (lf 96768634470564)) (node (lf 132505178579089) (lf 9150539925943575281722) (lf 132505178579089) (lf 132505178579089)) (node (lf 110621361578709332299202606) (lf 855785095410728998) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 47832446984211) (lf 425995) (lf 47832446984211) (lf 47832446984211)) (node (lf 16644513944) (lf 1117015860944044072) (lf 16644513944) (lf 16644513944)) (node (lf 1761433) (lf 136355146301546) (lf 1761433) (lf 1761433)) (lf 8523800663)) (node (node (lf 4228112411) (lf 1008889885857480728) (lf 4228112411) (lf 4228112411)) (node (lf 15369543875) (lf 112155286749236) (lf 15369543875) (lf 15369543875)) (node (lf 15101321377) (lf 9371999958209550696550) (lf 15101321377) (lf 15101321377)) (lf 3244301))) (node (node (node (lf 1368199) (lf 3342663) (lf 1368199) (lf 1368199)) (node (lf 126455515504774) (lf 9150359765465805717532) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912724082829) (lf 1026922976333217846) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642281) (lf 828752501456273430) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10805715085) (lf 3342703) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 119852807651368) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 117661435084876) (lf 14295916739) (lf 14295916739)) (node (lf 140203773452495) (lf 909828291610361904) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 18143619768329) (lf 13691314252) (lf 18143619768329) (lf 18143619768329)) (node (lf 434205) (lf 981879282806980652) (lf 434205) (lf 434205)) (node (lf 1558297154224209946) (lf 8265105231896812109908) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 25233924200)) (node (node (lf 53328528744465) (lf 1143997876691959832) (lf 53328528744465) (lf 53328528744465)) (node (lf 56630687948871) (lf 1035930175722176564) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369789635) (lf 828752500516749320) (lf 15369789635) (lf 15369789635)) (lf 3277079)))) (node (node (node (node (lf 548875) (lf 3227943) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 8486421091800106762264) (lf 2886000675) (lf 2886000675)) (node (lf 14027382921) (lf 1026937269984591924) (lf 14027382921) (lf 14027382921)) (node (lf 1044961022799544484) (lf 6493920523659648335884) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 81000834017446539126980612) (lf 3473749) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 7896044218846057807900) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 1117010363385823286) (lf 14027448519) (lf 14027448519)) (node (lf 1630361895557480490) (lf 999892582073188378) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 945853788350218387) (lf 3219847) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 97318457409680) (lf 14630469672) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641372183) (lf 125358687682646) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194321) (lf 999913478834339920) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416458905) (lf 16644104312) (lf 12416458905) (lf 12416458905)) (node (lf 1597507) (lf 128654404042796) (lf 1597507) (lf 1597507)) (node (lf 105785658223678075989245982) (lf 8486511197877514797142) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 1148553160883421374))) (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 8412697165899917639704) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979639883) (lf 1117012562409111604) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407277777095) (lf 999876089398640652) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 385031) (lf 3375457) (lf 385031) (lf 385031)) (node (lf 26941055131661) (lf 139648446742556) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502292496) (lf 117660227125306) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856897103) (lf 7305658340891777351716) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117108525670533) (lf 10470088732) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557072917) (lf 981902372551442472) (lf 3557072917) (lf 3557072917)) (node (lf 135804653068487) (lf 131956428636256) (lf 135804653068487) (lf 135804653068487)) (lf 2023635)) (node (node (lf 88521223348365) (lf 1144046255204073483) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 9371927868729675431980) (lf 1613893) (lf 1613893)) (node (lf 9371954918370892693662) (lf 9150621011627589025888) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 3309887) (lf 13221601413) (lf 13221601413)) (node (lf 56628540153895) (lf 1008892084880736284) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053962173398221003) (lf 1080992560946430004) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 9076870068535266164902) (lf 828759098391920660) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187857) (lf 3309929) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 9371954881531346681884) (lf 1433647) (lf 1433647)) (node (lf 132506252353681) (lf 9150548933142830039098) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192090831) (lf 936849888703545382) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84023517546408279781031942) (lf 123154362794036) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576050203) (lf 1117018059967332392) (lf 34638576050203) (lf 34638576050203)) (node (lf 2040021) (lf 139654620758136) (lf 2040021) (lf 2040021)) (lf 7986667575)) (node (node (lf 6375858207) (lf 94568200896536) (lf 6375858207) (lf 6375858207)) (node (lf 14295867589) (lf 123151745204276) (lf 14295867589) (lf 14295867589)) (node (lf 15101206689) (lf 9150666053121420951658) (lf 15101206689) (lf 15101206689)) (lf 3162383))) (node (node (node (lf 79790579942186610048679940) (lf 3260747) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 954848888547082268) (lf 57727112241189) (lf 57727112241189)) (node (lf 936861435992506508) (lf 14362001462) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13282196226605860028456) (lf 855785094336987158) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 11879456905) (lf 3457393) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 131948911951912) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 126457528238156) (lf 14430134419) (lf 14430134419)) (node (lf 8855513644349823500462) (lf 891817192172601406) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1261025489527668744) (lf 14362001415) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 34638576148527) (lf 1116987273641361452) (lf 34638576148527) (lf 34638576148527)) (node (lf 14899962066) (lf 8486529211176512684116) (lf 14899962066) (lf 14899962066)) (lf 2089087)) (node (node (lf 10625756950164884619280) (lf 102264782405656) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027736550504854511622) (lf 14362001460) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15504007331) (lf 855785093397463048) (lf 15504007331) (lf 15504007331)) (lf 3162395)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 8043735262827291246616) (lf 15235063971) (lf 15235063971)) (node (lf 1712325) (lf 1144030862041055284) (lf 1712325) (lf 1712325)) (node (lf 57731273482311) (lf 7305577262904345001996) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 112711552868493) (lf 3424599) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167038635) (lf 8855274910680699322396) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 1026943867054456886) (lf 14966972619) (lf 14966972619)) (node (lf 131407411765419) (lf 828752502127362080) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 29139004497941) (lf 3408255) (lf 29139004497941) (lf 29139004497941)) (node (lf 131953275027600) (lf 15704342568) (lf 131953275027600) (lf 131953275027600)) (node (lf 12618104422856248573974) (lf 136353804124246) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16175145137) (lf 1071984267011932264) (lf 16175145137) (lf 16175145137))) (node (node (lf 85232590831888008332066826) (lf 981896874993221643) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644342851) (lf 8043699245025388494892) (lf 6644342851) (lf 6644342851)) (node (lf 140202833862871) (lf 9372026971011221946454) (lf 140202833862871) (lf 140202833862871)) (lf 2040049))) (node (node (node (lf 4630585349) (lf 3506485) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275589) (lf 9371927857734559154200) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385855918090) (lf 1053965465221333044) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 128108608413863) (lf 855785093665898508) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723245044590002182) (lf 3490145) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288703013) (lf 8634031075386093895708) (lf 3288703013) (lf 3288703013)) (node (lf 14027448525) (lf 126456320278586) (lf 14027448525) (lf 14027448525)) (node (lf 61030076833871) (lf 909828290805055524) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 954846693886673028) (lf 1105960) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512784544503578662) (lf 1144031961552699432) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798001593970114710) (lf 128658162139236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1728691)) (node (node (lf 10537304204) (lf 8043483061248158040088) (lf 10537304204) (lf 10537304204)) (node (lf 55530505150469) (lf 9371954890327439704108) (lf 55530505150469) (lf 55530505150469)) (node (lf 193520556818512) (lf 8855473108646722584676) (lf 193520556818512) (lf 193520556818512)) (lf 3178761))) (node (node (node (lf 7231862348606289805445) (lf 3195205) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 94568469331996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 1144046255204073524) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500755045) (lf 999900282278887444) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957261) (lf 3441003) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 11543085096) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 8634085135074296856634) (lf 6107603027) (lf 6107603027)) (node (lf 132507192058031) (lf 8560145025396877279270) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 711652314142883974) (lf 139646432870411) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12752216242) (lf 1144040757645852712) (lf 12752216242) (lf 12752216242)) (node (lf 1843353) (lf 8486529206778466173004) (lf 1843353) (lf 1843353)) (lf 17114783975)) (node (node (lf 12819095703) (lf 83566508015640) (lf 12819095703) (lf 12819095703)) (node (lf 14295801989) (lf 131948911968308) (lf 14295801989) (lf 14295801989)) (node (lf 6778806339) (lf 828743704423596040) (lf 6778806339) (lf 6778806339)) (lf 3293455))) (node (node (node (lf 9740061028098951421958) (lf 3440973) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 26940786647049) (lf 1035913683047710748) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 15435874358) (lf 1695823) (lf 1695823)) (node (lf 136905372803303) (lf 999900282413105174) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14027202705) (lf 3391859) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 116553870131240) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 139651667968076) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 1044939579503476798) (lf 1974385) (lf 1974385))) (node (node (lf 88520954929289) (lf 14630469643) (lf 88520954929289) (lf 88520954929289)) (node (lf 11732412989545260630046) (lf 1144008871808253996) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1826911) (lf 8855473099850629562452) (lf 1826911) (lf 1826911)) (lf 1720444884563509310)) (node (node (lf 123705863938201) (lf 116558433779736) (lf 123705863938201) (lf 123705863938201)) (node (lf 14430101703) (lf 15435874356) (lf 14430101703) (lf 14430101703)) (node (lf 1876069) (lf 936849886690279432) (lf 1876069) (lf 1876069)) (lf 3293467)))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 8265105198911463276568) (lf 12013887651) (lf 12013887651)) (node (lf 15637979273) (lf 1080981565829988404) (lf 15637979273) (lf 15637979273)) (node (lf 61029808136231) (lf 8559955859918876213260) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552966797) (lf 3440987) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167022243) (lf 117658213859356) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040845519) (lf 1053967664244621366) (lf 16040845519) (lf 16040845519)) (node (lf 130857655943338) (lf 882806692772347936) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 46731190509573) (lf 9060024331) (lf 46731190509573) (lf 46731190509573)) (node (lf 3959857203) (lf 1035940071326973992) (lf 3959857203) (lf 3959857203)) (node (lf 14967038151) (lf 126458467762266) (lf 14967038151) (lf 14967038151)) (node (lf 974947) (lf 8781650089261079969866) (lf 974947) (lf 974947))) (node (node (lf 18143888236557) (lf 1053959969609433174) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 8265105209906579554348) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612367) (lf 8634085152666482901082) (lf 140202699612367) (lf 140202699612367)) (lf 3162371))) (node (node (node (lf 4630683653) (lf 3424567) (lf 4630683653) (lf 4630683653)) (node (lf 94569074278532) (lf 8634112137980363456536) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206509478091) (lf 1053967664244621364) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805726941383) (lf 999900281742016524) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695889) (lf 3424613) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 8634040082585348653084) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206733) (lf 139650460008506) (lf 15101206733) (lf 15101206733)) (node (lf 110621361578709332567834702) (lf 1071957877390688292) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 30238650343447) (lf 11543830572) (lf 30238650343447) (lf 30238650343447)) (node (lf 2031801) (lf 1117012562409111592) (lf 2031801) (lf 2031801)) (node (lf 14430150809) (lf 131956831289446) (lf 14430150809) (lf 14430150809)) (lf 8121147495)) (node (node (lf 2214846487) (lf 10200875032) (lf 2214846487) (lf 2214846487)) (node (lf 11953940565910645915652) (lf 9371999926323713490988) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1843423) (lf 9150666049822886068324) (lf 1843423) (lf 1843423)) (lf 3293449))) (node (node (node (lf 319495) (lf 3211591) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 8264916049926136627228) (lf 127005338427555) (lf 127005338427555)) (node (lf 1495239061920104516) (lf 954865381221548086) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 66527500754985) (lf 6125039690877872898070) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3288604689) (lf 3244399) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 1116987273641295912) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 8855473085556978401338) (lf 5839151123) (lf 5839151123)) (node (lf 131407411994831) (lf 855785095679164458) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 963857191810515078) (lf 12482723847) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 483381) (lf 94561624293420) (lf 483381) (lf 483381)) (node (lf 52232909840411) (lf 9150621000632472748108) (lf 52232909840411) (lf 52232909840411)) (lf 2039929)) (node (node (lf 1318945) (lf 1008889885857579032) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 963872580610506804) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913024035) (lf 8191029983444245594120) (lf 6913024035) (lf 6913024035)) (lf 3227925))) (node (node (node (lf 106507) (lf 3211601) (lf 106507) (lf 106507)) (node (lf 10920940892388331929636) (lf 10469425180) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449747535) (lf 17046683702) (lf 7449747535) (lf 7449747535)) (node (lf 16712016101) (lf 8781587010278994346006) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812111379) (lf 3375481) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 963872580610506792) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531270608053633044) (lf 125358553464916) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 62129454063665) (lf 999906881764573252) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893321) (lf 15301640203) (lf 10268893321) (lf 10268893321)) (node (lf 140200551866543) (lf 8486340038001930223660) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690034719) (lf 9372062998708729348180) (lf 53332690034719) (lf 53332690034719)) (lf 17114783935)) (node (node (lf 8264866511433774596240) (lf 125354526933016) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 127008023109831) (lf 17046683700) (lf 127008023109831) (lf 127008023109831)) (node (lf 1603338648727339044) (lf 8560181037701221892104) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3244321))))))
set_option maxRecDepth 524288 in
private def p40713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42761cc90829fff3ffc05b509b81ee4262435c90f10d5426617280cc8f9f016c05b87cf121a1edc03980070491425e18680cca00302dc800814ca12b019c17380cca123071c0409090a12716cc2594fd7866a3f5a848c101066a4082847c0bf062d4236018808ea0fb036c240907ca11711e402d839907d5422602d83ea8fa71f4c05b508790fa12c23e9c7d30f7601ca3ecc7d9016d421602d81670299420e3438438a10316d47a4507f8f76220283ec27d0f4f016c3d3507b8f520fba83cc7cf016d0926124825691ef244447b872aa0ef1c6418b507580b609b401a806ea0e71eec413507182ce036413882d31fad41be02d803700e141b62da84b2a0d702ec06387710d8e401e37b83169faf016c80388ab1026095400880071fad401e02d87bf0fd2401a7ffcfff04b52136471884c9fbb02dc7ee81eea0d31f943f94fe5802e02dc7f287a2903f22ac40f506785d61bc2832c06503b2148c0ac485991fa2162831c24520c3084c164505f8e1a3d3a433c85110cd417645587f69ff73fec05b505b809a0b0482cc213047d1f463e880b6a0af0d3c7f3c0b71fce06527a4c0b709663d243e747dd8066016c06c819d00e21f74091505581d20c3a829d02303d1414602d80d1011601c4827c7bb0f8d0a261a78288a09b136c2bc8564a09715e46d648ef80ce23ba824c4d709f1411e041828899730d7c65c48439222210a822c8e310391db63b68346a087221c42887cc8f97207c45587caa08303a4161830ea03303a4161901884c30b9c130500581760304802503f89ae3ee23d8c7b1112123be17388eea07b3dec2dc503b8e7a1d8a81cc917113b244444e50378b723dec3b24903920a240a3ebc7d7016d40d644c88b91239222e488888aa0671d1c2c18776a063195c79f4913922a244c7d947dd8fba243c3dc502f81da05dc03e502d89260332815c49f0b59202e072880aa05301940eb8156a04f02dc7f2881a9033243440c5025841e187c12e480f91fa203a811c7ff0f7723f43dd502180ba02dc800814ea03f03d42e58204a03b206c41283048f8b243c3e24fc59f8a0c1280dc5ff1f9f1cac7e788baa0330134050500b8106017c107900b0516203480bc90f10353ffe7ff880ea02b017c8055013837a067c05b808d1ff71f3c48687c29017010c05047ab808601140db47a990ce02dc3d587d88f43202c40987a10f521edc4328ffa90c31f4c05b47a7816e1f3c3e987a10f4e1edc4308ffb9ff601ca808c0b707d61f4c807c8fd10c1403640988ab10c9402e1078256a0130e6428783f0a00f01bc002814a904b243c4125005808a01f2801c48d01993ff67fe80b68fcb23f43f250018fca3ffe47e87d29ffb1f547b1814a90571ea44154ffb80120faa3f0c90d0fc13fe60b0807c9fef017401a80d902ce3f0e03780b71f861eda7fac2f31fe7019c1304ff191c61fd27e9cfd310153fbe0e2814a9fdb24344054feb80c601f23f8c90f0fe12176486885c9fd302dc7f3c7f11fcb243c3e84fe38ff607aa7f0c0df1fbf07a405b8fdd9f861fea7edc0bb061d3f6608281568fcf1f9c47188109faf052c0378fd58fc23f4e48687b69fa3243c3ee4fcf922a23d27e6c7a910253f2e48b88d5922223527e4c0e103d1092640980b70f521f5a120c241003a09227e3c3031f8b02dc4118fc3921a1f3a7e0c04b01413efe03382f311df084413047af8f5e23ba79acf350ec13ef600f8f39805608fa420c4a308d90e1e39e8f38870b0e1c06383848f671ecc4204fbb8436087439c4fb989f63ede44887650f631ec448447b58f6a244a7dac09508e93ece39e87769f632404418c91110611ed63da88ff0ec93ebe06585ae9f5b1cf43b24fab842e00b27d4c88d09f53e9e3a487769077245441d4fa583be3e8e09681b29f43135c27d4f9f82860ce27cec31d049e0cda47cc8f90e552236482888c8fdb1ec43f64f9b9112226e48a889a9f33226c48a88fe9f2f03cc18747ad8f5a20fc19c4f958e56227c48288f89f27222444ac91511293e461ab8359064e0a8a419c90510653e3e0fc81b49f1b1d3c7c5c1430a293e2617782a09f0f0bb41514f8587b611b27c1c3bb002e2154486879e9f0311142364f7f8ec23df62db8f7b920624144594f7989aa13e27bbc21504260d6a7bac35706b6084c7b9c2ef0545356e24d8d5a9ee314c4295810e9e8b018c077807c9abf041c0984d5d87463d126adc51f1ea9356624a83a308a5355e6ab8d590caa19846af4d599ac2195c6ae4d579ab6356432d8d569edf04c401382449edb001c00082d304ae3dae1828f69901624344114f67817e03240ff4f6590c63d8e47187e69ec318a431987389ebf03140164217842a085c39c4f5d892e114a7adc17703f93d6624f80cc9eaf12447aac1d50b513d4e07681d102ee07fa7a8c0ed00c6062c03e48a5921a2292103c171020a04ca100c207017608027a7c0f3062d3d362578f4b90ba3d26486887c9e8f0bac3794f45892a112a7a1c1d503f916ae1ce8f428b4f16ac06485a69e8711947a0c48d08953cfe3b185ff1e7b240445ec91111793cee3218268899704240d944bb8976132c0664f398ec63cde3ba8f3591fe3cce48a89129e631d043b24f2f8e661cbc326864705ea0982796c7430ec93cae1b48b909e53139c274802c84d3086417682689e4f15e4792c4db0ac5) (ReplayFast.packedGroup 6 0x1a3c3b091839206235a8c0c4a908c145fe3c58356a2fb41348bdc89f22f3240c3b251778baa1a3a8bac4d70ad145ce3ac878ea2e3017c432900f1f9a21840068256a2df039c066516d803608fa84fd09f0c4545ae02780a286fb0d3c1be511581ea44528b4c39922cf0fac8b2d0a500e5458e0ea80f52155458602e850f12223d940a7515f834e022a8aec03701b609f4039515b8bd61a6a8acc2d50fae213c1bb5157806e0fac8aad0a500e1010e02180a2a2a70bac38984930ddd4546275856ca29f02fc05e90ef0bd61bc28a6c6f90c321b0a8a5c1c1218d452606b803d08ba023a80ec2ab041a40728a1c1af228520962f98824a28f00a40838109080218e631c863f0e710e9e3b785b0874b0e9c1d28738a0af020c16d9056a04f020c16d834f204d45167e98256a287173c100514191b2227c2b1513f85d6410289ec2e91f2d44ee26b8562a2733ddc12251378af207aa7edc0c71fb5403610590751fa6095212cd00d04b144d61b28122a0ef03dc83b51338e2e0c5a898c19f03d144be23e88b8a25b01940eb80cca2570ba41875129806211740389127a09e0232814c17d2052449600d8feaa2471794305512183ae0ba41c1511f82fa430288ec2eb061d446e175870d062542ce03290b2a2331e6c18b51178aba066288ac5c50405444e1a782db0fde20648888011051944461a781c70329443e3f887fd03d144360ed8f58a2170e441f451098d9e0332883c10502bd43360eb80652199441612b9103802a0faa87ec49f21f94406169861b0df61b0a7acc2f71eb1403680683eea1ff408c0f550fd8f1a43ba87dc6050e710e8601880d1074143e622e808ca1ef00ac12250f58ae616c2879c8b90fb21edc433807321e300241f44f6b9ed6095a7f1c8b91fc5421e45c9086a1df0bdc37950ed9eee08fa362c8cf0d8943ae291815ca1d30aa405250e78a16185420050e586920652123c217048d438e3dd8072a1c3011c7f550df8c3a43761c883eaa1b7075c86cc10502ad435e2e98f3ea1ab0bdc869c49d01994076168901d051542ee43e84aea16b1e3417b838aa163144c44cc8990e551f2e1a483828743022c3e5828a873f0e841cf8738a14f072445c50a385ee1e0c1c5418381da060c84ec0451fd5424645b85b6a11b066c100508982ce3fba842c35f0245420e2e08204a0fb096c80683eaa0d7122c8354ffb80fe3fea124c05f04913ffe02f8ffea027034c809507981c6429a838c08520f941b624090a28f4301843d04ff7837e3fda144c0830511414606e84aea04b11f4836500b85aa0c22804c08521053dbe042909c9e570b7c848491580c24092488c48320111f7607f87dc921f01fc828490d80a23dba482c1bf217523f603490b091f706fc84248f9837e41c247ac47b211123c603f908c91cf0b64805407380b601ca037c05b00dd01d602d807480e3016c038407780b601da0cac0810329095602f8254811f01fc047428b81060a2a0cbc081032d0666040819887db01841f643eb80c20faa045c07f011510d6042843487d301841f443f180c20fc21f7c06107dd096602f825884bb017c12e425780be095a12dc05f04b5053e02e814e829b01740a6414b80ba052a219c085086510de0428436811b01fc046409180fe0242472c4a908bd0a36041828c8873021421c48e39e562aaa03ec06500f923760bc90b491b3241447c48cb920a232a44bc905112d20fe482883e917f241445f4875922221d200bc8fd002d201e47e88068fbf23f43ef48b9921a41e23cfc90d0f3d21a648688dc90a72434434483990a620e240bc853102d22de45c88b6914722e4451489991722262448c8b9112121ee45c887a91a723c446c48cd91e2233243cc8f110f1230647888c0908b245442248d1922a234a463c915118d214642888e6915b214446848ab90a222b2443c851110d216e428885a8f4b22ac3d248cf91562392454c8ab119d2026455880890af238c454480191c620023d1c90f0f45211e4878856900b243c402472b91f61caa422c8f50e550dae422836a8f4b211c1b540178f4a005a3d1c7a3002d1e7e3cf8016a18f036402d90c6a1a30d3c0e382db06ed3fbe080805d1fdd43160de90c4a19f03940218fea84c3019c1304d5b8b82356a6afc0511abd3cee0338f3a84cb019c132426380ce098a133c06704cd055e032815682bb01940ae415f80ca057a0adc06502b50566032815884d3019c13450cd85ee40b2865c7ff03d140be0328043205d432603281d102f2055a863d05300dd3f660e8806502e23f62862c08101fe06740ca48258be200b20bbc2d501be0c0a0b9c06503a205dc0b9481b904a206a7fcc04301ca018c7fc4f578b8a3d5a3fac0810fe941762e08200880301a420047f583321fd414650458b5a16bc27585728feb41143fa484f9156213a409d05d1025430e2c18b9c90e3214443850c1808e3d1203ec04500f942fe260846c8fdf24343f750bd80fe035415c803b011542ee07e8163029542e60d481eaa16f08c479f50b580ce07440ab50b383a20332813d02705191f5617886f4816f1f5405b4f51808e3d42858c0f7215f123c06650ad81ee42ae24880cc9ff73fec047417382e6055a854c17700ca05640b9c01b205d01f60b9807ca14f1bf425850a590ba1eda851c05b010a1ea484550a18fe2217a84fc8f71191)) (q (ReplayFast.packedGroup 6 0x6fc7014e83837e3a0a980ce7102ce3a7a97fc7b11ef14bf6338875b25c94bee39e8772a5f3111434d52f7813e11d2369c7570da54bd60c78204a5e70e642195247838a491a842d08521894bc645b85b8a2cf00540039166a5df00dc0389157877a3c8e42387b89e3b174c2fe4e4380ca018c7214f1b823a140276ed0750f6e094c45c4e63863a398a762c39122ad3abe4a2823112f937ae034806700c637ac75782771d893b6e83983049cc7174c8f5874d1f9d392e42383ba9c8737947218dd700ca018c722c1631bb9390e0328de500c6378a6f2cde502ce05a47214de59c9205947304ddf84ba1f9c0a74dd98f22030406285450b5e4bbc2a7806302c202e40328021003237646ef82051cc605a409b8e449bb31e4406080c50a8a16bc977854f1c96030406285af02c202e40318021003208146f28163026e3762725c161018202e4010801902ca059c10281371c953b6678d8edb1db2186476e4f1b9e463c6c30d8f1c9e47187430f8f22a5df156449251eda3da22ba848d09112394b7e96f8f8c8da701a403386d30c9d4bb615e830ea5d70d7c4b052e980ce018c6f48ec304ee3ab2973c27104da3ac2972c06900ce4b8e2f1864ca5c300640118244a5bf22544574f9389aa4b747c98f8ca5bb04748f452db8f7a218c1f4800900e14b6634b86990c8d4b5e16982488f431e8412b52d5820e06ca969c20b25a30b8412b52cf895e4b368718880a597216443652c9819202fc0bd8204a58f02fc05e878d0de94b1623492c3873a112a960c2d701aa218295fcfbb1fe54af62af8198a5770714080814ea57301740e687d6a56f0eac39c417182e2056295ac2d904b94ace029850707c514b6086852d02bd4ac60e5814e956701443084a1989321a4c1d5844c93c3234c450482f91a220ba4dcc9e1143226e408e8ab29433045c0908a1893c3278453a8119181d4abe03380cca55b240445e85fc9f631cfc3b048358baa17f2391c6610e4623042ff871f0e4e1d8c7d883308e4720d448383310e461d8a955c1d324114aa62be92a90e4a1c843448fcb0ee54aa62be91f5253920de1188331106a20dc46088910bfe1c9427d52a78e4a13dc30052a5888a11ca946c5e325194a8e2f282910d394a862e48474a53f1a9c8eac5d523aa1a2294ec57d0ac54a6e35285db0d114a6604f82c8a52f0f1c1ec802ca52b0be43815293849e3b4a948c83106614a3e0888330a28b4514039528d8cea182a945c72b2513224427c5287885a3c9a942c7590b514a0e35187749c8f3924723819f1c214a063328f3ea4ff121493ec6c7119e1f5a93dc371070d49e62ea85fea4ef10b434452758cc617fa939c42d0ac549c63a78f9ea4df10b434748939072224a936c4e50ae5189e3138738a2d312048b452698e8649a23d6c7ad123149ae3d98338a4d30ce4485c7650f671ecc4855267806201c482788f0a4cb1ec427d526391b22462930d06f1faa052a92fc2e724a1497602780a4a4b7087c1108738a4b30c9c92bc73904420d6a92acf270af2227445885b8a4a7020c16887d6a4a30844131524f8b5e02ec268524d8b8216ba925c0f709a1492630f83eea48f040480052458276114a921c085090622e2920c27d1da548fe16f81cf10c148f607482bf014948ee3a28774a47303cc91bc1d3019948d6079923383aa0332918c2e5057a084c15050e181da4382489c91311fd48be2ea8f3ea45b1984301922b9e7a1d8a914c5d50c01489e3a18760a44b116422b8e14a43b48741a252238e0648863d78906a43f223446b521d83a648728aad15507d148763cc8204a43703d40738e1aa2cb11ec8b283eea433063c19e501d8d0e407290bc03108b2023290ac55f086520864288820a427014409b52118c86098a907cff10f920232906c1c502020652905d07f0961482617780cca40f03f40808e04a40b1e8c3dc500180ba4002901c1c5032a41a40a6520180aa47fe3048244a08f02fc05e878d0de1206e16883031036411a8fec2d1041a0aac14551fb891218641f551f98dfa0c228fbc36d05060d528fac8a3123a228446986a70d121c7c3b9431981d20292188c319017a0c428f9c09f03712bae8f98aeb15e2198c6214aeb8cce198457551f398aa2bbc3328c40a3e3028c16451efa3d2160c44491ed9e661dca8f5c5d30bfd47a626a84faa3cf231c45d51e189aa47828f2c8bd0bfd406e2e9901aa3c7160c81985b9116e24728f0d03309f6223448c51df8cca1d828eec73d207d04ee275856e826b04ec00d8134a3b71a9c3ba51d985de0e2a8ebc0eb09a147562fe91d3917e235a8e8c0eb0149473e2be85b8a39b222c45e85fd0e4a13e28e5c4e50a11472633e860aa337027c8cd51c7813e06da8e2c6a30ee546c68d891b8a387160c2dc51c1911a13e28dfc8d30d1d46f61ed8610a3770a5c1ad51b98d4e1a328dbc5e50d3546d61b68356a36711142b651b191a221ca8d7c8b10b6d46b61ea860aa35717a401645678afa159a7d4cfa9113d46a61778388a34f211c43f51a592021d928d1c12f0a1146862f485e70059467e25185b6a33b13ec27c8111075e466e0dc84752333077c25185baa32f13942b650978616425a36dc6db019946560fc81f30199464e4818f2ca3230a5c34e518f8bca18328c6c8791141462e10982a2a313021403f9180a30f02140419176a30b) (q (ReplayFast.packedGroup 6 0x11d29ecc01f04892aa65548beca37f3e643b14fb9913645d2554cbf117ea45d42ea91bf1141267e4cf8aa8935b3edc280499f888210f404f899f036e06d42b784f3135a0b34109805127f126b64d682e501e60a9c84c801d03e204da4d6c02301860a9a4cfd3d9013e10f4220842b051e0a4c8e3813b036a15bc088810909a61cbc399873706ae074ca02806700d2428c1c586510f2225ac4cf8971135a487c8f449ad93164a6c4c0499f935a3ee44cf5405805a48e402882cca7b310f422093d8a8032fb49ffc35f19594f669ff809f036e06d42b781090f36500400e93d902560a9c0638204a8034fe409b81f12801500e26092f6a803008c109909705994ffe04f828f036a15bc39b83570f26074c1c5491392261d92348c5db0d6a1a429fec6a70cc23cd29fdc7470d461f5438487730c9a24641f288970a254ea6109861095532aa45448aa927514fe615393f7818600b29f8c67b0c91478e1e88610955315bc27987370e66134c09d829306ae0db48f18aa90f361e543cc8441276a4edc01693e306ce2a945578aad155619849f4c6a7070d3ee63a08fb895530a4c14193e927e20d9c554842b15460db45578aab153e40cc7e591b8a7eb015423a53f387a611d29f8c4410f220d9c9db8aad15522a7c53f802d0e820c749f18765154a24042ea88f6a7d30db43c9879706ce2ab45518aaf153e4f9639e87b52065478e2b7873706ae0db414984f30e6604ec220828308564f949f491e30f322fe45ff8bfb23721a9c469891b0eea1cf43a38c20a3c711049f4836d23c54fbe8dc86a727db234c9f5c91b0ee94fa6215879117f24edc01693e327cf2fd45fe8bfb17de1754330874123094f962b7873706ae0db409d879b0f26478e9e091e197fe2fcc5368bef23c206a48f153e387be08f430853e1898219f41e88428a7bf240c81d53dd95a604846be53db87be11d29ecc4c7061a11d402a82cca7af0d9c55153d58e7a1ad42ed93750d214f4e8c18fb0a3a7474c2ff53d185ca0c5a9e7c2cd0c121c729e6c9010ec14f2e392868ea7932a249d453c783c627fa9e2ce551c9216d472b4193883a064a9e1c24505994f065f693bf86ce2a729dbd3b712894eee21093baa77b086417682a6a777102c3254ccf86be333a9dccbe906c629e28e0d1c111ad2a361af836715194ede1b3892e95130d9c1af8a88a76b0d9c55453b385e21bc29d8c73d0e862f6a9d7cbfd27564eb63328ae2a7572ff45fc8bf517fe40ec2ea91830d1d4ea6536836317b94b3e06e92cea0af071c82b5027838e409a956c65725594b6e06e92daa58301fc96053a78cbe4a4a8fcc0e323f148fe02f923ea3df1d1c8f7524f8922493a8b2c0dd22c945860e6916086fb0b6c1be514d891245328a3c49d228d4e9623f9078a0db0374836532380764c8a998c05f26614aa635392a8a57b072495e52498912492287cc0d721f148e61749238a49b075492652038202480a8afc03922bd44a606b912885130b6c144502581c24092805c0df2015402624290089edf12047b7491585ba2452488c06112211f760b487dc921f00c4487535f80aa4d7a9abc47926ad4cbe01c932ea0bf0bac82f417183a205c29d1c65523d54e8617a9210a16b076c85a511583aa4452814c0ef2051241602e890491e30344478538da71a4e5c052539f889e1134272939d873a14229cdc44f089a0ea42b7539982f63d9a9cbc01d003e4e5615180cb08994e4e30f87a0a72315bc9c7c73706b54e3605e80bf054600ac226538b893e0bc40665389895216da9c3c35f12c54e161b28940934302144d08f27134d4e0e96e87b18f623cc29c0c2111fe549d61189274a6ff45ec79348f390f623ca9bec659045e47aa9bdc2e704cd4de6013801b04894dde1088264a6eb460c3b253738e6a19329b8c1670c9d05de1558176a2cf126417886970ddd1e868b387a0a1d3220437e82d7096211548748306a6df127c0ed878d0b594ad610792b4a6db166c09d536b86be27629b4c05102714d9e656836315393366330865b19b14d961da9228862b0b0c18a536381de0c5a9b0c35b057a3dd27acc06301ca3d62021c0e500854d7e15e860926bb084c121535b89ca15ba9acc5ef00593cd639e8f350ee54d5e1c9845708654d561ad838c9f0f08647c3535386220b941655351808217ec1de534f8be2110c34d511981e64464102534d8c8e1d6c0af46ed83ae0e2a375c6eb01961bb29a5c297058d41a683481989e930b5407186ff1e914d260408101038a3f929a3c39108f6117401e91491ff61f1c0a09345a01e0fa2956c73f0ba64ab43b152d18c3e4b42403c7c7100e08e29a1c7b50ee54c36105930ca6831e342df85aea67f488c3b0533d8b7a4cee2ae85a8a6731b2c3255337847e184299ac1cd2667143c0a6532f834e4cba998c083041e1e8a997c0d301194cb609287df0fe54cae3998508a6531c543055327a4421c02992c33511f14c8e15c808ea643178c305531f920e1d9a98ec71726154c6e3d88766a63301a403287330e5a14da98bc737262b1cc429b53138f6213e2988c20f0491405616c9014a01b09b4806530f922640ea986c26b25ad4c2e06180b9062d4c263b0884511fd4c1e431900f1ec62184005814ca60b178c30650138e121bca7ebc0812025193e16f8fd68c97193c396864aa5eb030405c92f4a607) (ReplayFast.packedGroup 6 0x46e48ee88d111d1487e2158799286a489ca16868f0baa30cc90f8c40a85b135c04f88d7111a06dc08884ff075e4bdc2468453004a477e014801f23bd489e6138c2d186230948dc88d511d64774331942ca3bb1a9c94f8701075e128c97b4c39836e04448ee4bd59f360a0c215879117aa51ac3ca8c39181e304c60a9185179130e604f946d09ae30e45e8947118654676a3787649873175434788d711b6240c44688b7233a30e45e78661244d51b626b809f28f6310aa35cc27185e30b45e691858baa19843a19184a3bf06dc0da813701ea30fe0f880cc97ab3e6c3c8809f187e30ac6088c4f18a2135c3308bd50e861d8ca37946a9f370a0c3c98f9b17da1e6c04f842b23be135ca368fa9186651ee2ea868f11ae2234a3d5485822213eaa36cc45187a175434788d711b62234a3651df8f2e10ac6138c2f1862175439e868f11ae240c8ef8ae69f3730ac7cd8c10a90707d409b548189ae027c62b947f8e7a51f63b28901111651ee27d8111036d51e604f879b28ea0f2c6239477818a114aa3ac09f25ee4fe4246860b28e70eac2295471a8de3cb2623c3cb07be114c01680bf019206dc0da8127040930de3c98795013e35646158c1118a230dc62784d707a24bdc246845307565154623945d28df2404484888b28db22dc8ce519b8f26516c8b34fa989ae508c44f889d111a22c48ce4f9b88561e6c6298c371f36508c7d483af113a0444458919aa8d71e5461b41a5834a4f22a34c4a30e01519e2ed873f2611513e44888c294f712641788a7aa76b1d5c328519387560e743054ac78442084c3064a7b854e00ac22941a5933e0a0c2159193158e29ec0d293b5278150d6605943518214ed6a189461289e4ed4a1791b928cb1cf49ba54638e7e4dd494d54598e7a45ee8bd9422a89f51845fc8bff23721cf446b8903111a2fc426b944f17ee178ca2c5461a88e2ff2a2fc65b28924f7c48c545d8cb63ec2a27c7450d6a1a44a2793eb91a60db49f5544f89ae176c3a28691289e235aa2dc3d1251951663b084f90ca6480e1d7860a834b10ac3ca9439034a0d9c9eb93c1155a2a8426b945924061e3c8b9873b0eae2a7c53f8aa71e4e0c742ed8f94a407135c1a4836d14fe0c743a192690eca2404445889d09f645d47939202a8b30a0c21586a30932459c34684530bc6235c1ce89030c16194c3b34ad1844a1842394c72909f50696a1c8bfd27820a4c1478d59050610ac5fd81a515a1515e7cc8f2c95a33564141842b15a229ac796890111aa4a6c347945714ed2b46141842b0d462b4434641a597e2069494d868d0d1e2fdc35194578ba251520d2c4d711ae236c44688a3034951563ab94539fe61942901c11d240529ee5639193133e29eaa23c367155950fe3308702a86350c45fd543d89321bc2569c36715a53ea6a1184d71f5150d6a238c16a43f309c9548c44834b45d40d284fa94f70a0c2158a7b276a0d9c5558aad154a1754330868f11ae240c3b34aa992021d9a53dc42b27822fe45548a7b14ea17543478ad191ae240c7968a6a95532fd45f88aa90baa135c0d2868f243e13ea563d193133e3564a1e80bf091a2b44563540da85e2ffa568c3d1281919ce33985e328752b1e3cc8791050610aca1c943f27ae4f04a179435158e0d9c56853218ce64c82a28c36d289f236418d8356a89b2354a25c8eb0e01503633f84290c26011ca065039986e313c6298c111856311c2be9423207251263a286ad0ee5511e60992a9181950962ea9274958f1754347836711b650945635443a7461c0c1358622a87b267c8c9943d08ce114c1ce83ab288651163b4860aa887114c00f8293051e0914166944181ee0c5aa1ec453073a11d404b943ca86f50dca1fcbf317fe2fec9548bf0a87b3564229839d003e1da4a06543b8ea6191aa1cd3b517f150de9eb942f286250d6954943386ce2a82a18c367155550be1b38aaea85b2bbc9548ae6a857093c19d4d658afa160c6b25429875200a43aa942782ae14da9d7c6a70d6a31228c9c99f275e464aa12c8a32847135c94e51bf97e22fb45f98bfd17fe135c94e873d237d50760168329279f13bc39c53af893210ec25c80c50f264f3c15f84750f2e10ac9d793b507a25072a10caa5283f1994525541d86ce503c5569413955e292c2ea873d216d4ebe15f84750f2e0a0c1e893ae9f3730ac61b8c5309ae4a747cd84f8a79f1e5c149842b0e3a1e4c3cd93cf08ea0274016867d2825363e2c48d8ea8371cf43b0838712021ad444e8c1d1e4e30a2a0ccaad155e2a9c35a8386a82f4734480541386520a0c1ab93af06da194c9eb836715422ab4a098aaea82b048408e89b2a82715f498753cf88d24f3c166940780aa09128c9c99f280e464aa08d3d7281e1754347836711b62a8454f88a31e4d503e1b38aa4a81b10a42ac8feaa80f501c2295193933e114c1ce83ab2326182c30882c127f1464e149899f08a6007c122842b133e35642298025075200a400f81390f2e0b34233828f012e03343cd9192a8170d9c53f540989ae3cb47cc929ca3270b3404b82832326077c95581d106ae1e4c3988537275e4f5c1b38aa124aa2a7a9e2c0e3210d464e1418793067e4ebc9e093b527ae4f142ea868f06ce235c556919314fd4f16552812127894ebe9d78bf4a80f0afca0350b78cca42daa03c39d280b130423a53f98e2a)))) (q (q (ReplayFast.packedGroup 6 0x4f9e1d1849508994f2e39b8356a62b15bc9c884f307520a4c226879b017e03247af8099036e06d4095820497a32f449d793cb0192114c1d59314a7974f2c5e88793034a4f0c851838b061619f438e53cb834a0d6298ac39d23912f463cd8bd1278131161ac81d7262a0d6a5e8d3af0f261e5c2158c4517a1478626b84d51b0531169e593d697a34ebc9f380c908a60ea43c981a51ab22f441b681d706b61cc429b91e097a31e4c3cb842b06aa0c6c5fc8bf317a217545fe8bf117fe1cf426b8f9528452f466138c43188a50245e853e7834a4ebc1ac835b064e1e4c1c580cb0616114c9ec82c6a7970d9ca178aad28b22a829e1c4670e360b229d7c1a52721255e5e68956a6eb1d6439c525592022274793519b9e4e28ba346d35b23362f5404f919d25ee123425192a1050610ac29d84c10a9e130c0da81df25561e741ab87310f1e1a8c92a93750d1a235c46d8903116e16ec7988d0ca6eb349434688db114634c47938d16a4ab344c69092551a59487e094802ca3bf027c1499375233a4bdc38d93c2a33b141c0db519b85264d6c5ea93751e5246741ed93e723361e6c3ca92a10a9a0b048ef91bd0c260ca42f1865306ae0db4a1c9461243e2ffc9d78386a3374d6c8ce93e70526466c21593cb28725044a2393d706ce2aac54f8aa11e4e227c481945b28ba2a9aa08c42b17fa2feca2d946317ed4f9e1498bd526ea3ca41ed85530ed2477c30980290582489a8cdcbd526ea3ca41ed85091ab214fc8ef8029020a114c29b848d0e5a466a9e5c3db098219f423a82c10c2546762a5919ca78f16242b1519da87214ec149935b17aa4dd47948283085646749e3941127cd4f1e149935b17aa4dd4794919d287210ac3c89436a73b050c9345375803e0f7404e922788a6123423a51df805a04c49ce519d85260a3c9ad842b0f261e5c8ee9439233a0f3c260899f08ea00a419482bf08a60d5c24c836d0e3a194c33c91df243f0d9ca0c51df97fa2ffca0d8bf2a3734f1c552519d97aa14fc8dc919ca3bb007c1ee809d08a612e423a519d826246728dcc0290652114c1ab91af81920e2a8cec509073a00b4194810f0dda0d5a7bdc5b91ef61d828cdc611058211d28c2cd211e4e344a81fc5831b053e6e1ee91a2933f0f3c28488e98aa204c20d2c99f034a027c4748dbd036e06d40c28f9aa0730d7c65d4f9ba42604dc166801d05ca0a9a6dec02700520a9c6d9c0cb08a536ae44e91ae998f00a400f8136997f135c626c09f187351bc3b34c3786be331a61ac35f196530561af8cbc979b0d7c65f4b5986be32c24a5c7971a8d23a60d2899f050610ac5ac8bcd186a252c60a88e91a0a34248dc88d7120640ec32d945b1a0123a66828cff11d2342260ac94b186a2f34141842b0f2a30546828cff230a31b24a5cc35179a252c149828f17aa0a0c2158c371b5630546268db3285a30e48dc868f0e3e31045044c39813e30e26d9cd231b66235c4818fad1a4d36ce8dc8d269b57027c2158dab285a45dc61c91b91a7930e661c8d4c9b57348c69388e91a3930de61a8bcd051e027c141842b0f2a305461b942d0d1e1c7c6234c379a4630dc46b89031a3a19843b34c37a2ee347261acbcd085630d461b8d051a0e33ec6848799255233f261bcc350f22341a61acbcd051e0a0c2158c35182a30dc3ca8d25285a353c8dc8d4a986b2f344a5828f050610ac6d58db3285a30d48dc91771a7136ce6918d1d1a4e17548dc88d7117e49d45874dab851e0a0c21587911a4a50b434785d51a75327e18e8330979b340c5e6809f193e30543ca8d2118723522651c3d125ed327e4a58bcd0526027c5ea842b1a42327c6518d2d1a921cf46208c4d1405328e7d48d48993f348426b8bcd013e1e54696946f19461d9c3308f2d193d328e7968ca2989b07dc8f9812b024e1724016839d25ed3056149828f013e2f5460a4c3785260a3c04f8bd50f3230525eac02528ed2f365ea8d211a0610ac5e68d2d0f32351a5e6c4d7179a3522615c4ed00592f563c88d4696b3267c0d28293051e3564141842b28f21e4c5ac8bd5185630dc6268cff013e0a0c2ea868f11b6234c451891b1b561e6c67e4dab8afa4a7479392fb09a633e435a81b7036a34043ad8fd90a6d313639e809f188f135ca3e4c41823a40fa61bcd09085650b461ac68f0baa34f2615c7971a9e341c215942d22ee1e5c2158c170f3636aa60bc4d717992f56149947917aa349c39e8283085634742ea8c11a6ea1a3a5eac7971a492d664cf81a50f260a4c6908d0328f21e6c26b809f17aa51fc04f8dbd1b6651bc3b3866516b12f5626b8797085636c46e88bcd8afa4a7444f889d111a22c42dc84fb03be04448f9494b85260a3c1418bd528f2252c5e68c1117e22fb4215942d0d1e176c60b94812372516c6264c1798aa46e462c4c11813e30ac6088c53187231425e6d479287a356421586730f3250d481c8bf1285a1a3434793af0bb631324a5c29317aa0a3c04f82830f22466c3ca8bcd1296305662392f7091a477c2294c0f898603325e6c42b013e30dc3ca8bcd1ab2135ca16868f0ba21c7c2ed94551896467461a4bcd981630bc6128bcd1e5a2404a3788d527952f56147828308563e6c5ea8bf9243e489c62088d5285a23ac6078c13182e305433091dc98831a3c2ea8c4523723102913cc27185e30b461888e98cc2) (q (ReplayFast.packedGroup 6 0x69467f549d9ab210ac22784510196126401583ab19f634246838cfd0e7a15f49448d0128a61d6c9bf8cf8a7a751dc32b93d2a93706945f65289a8ee3f2c9ea41a58f260692461c8352512230aa4cc4d51b11295e52b9394a8f308cc1188ad6a72b4e545364a5786ce295a530c36714c1495692a8760a8530d945c6542387160d549d4c73128a506963cb81a498a71524a1441a58f3606925dfc11d09f51a462f493a888c7314c1b28bbe834b06b40d2842b1a4234b46a494591a8d06963cb879b035a118c0d28d59262a114c24c8451097251fc608842b0d223494a3c8d308d2310aca1194991a360d9439e8bb30d22240481d865f15b11a462ed84d711aa23dca498690a93351647d4542397e22fcca11857d28b2228c625891d27a951e6a11857d114624746a093d58d6a1d143b94bd18ca640ec48093d51a55069623181a5035a51e20d2c1a517a151e65ea8451005600a4a0c41a5835a51e40d2809f04760b2aa4bc31d28e323dc8d25403876a4732940c4d70baa1cf4a11857d113e228445188d911a6247418d917723ee3eca623c365175d118e23181ad188d46fe1b28b92a2f70d945c44c47885630446238fa906ca2e24a2c8b929f530d945c34c4797ea46fc9d68bfc98232ffc601c3651729118e0d694971806118c6088d31035a10ac5e881a5013e0b2c1128d3b1a4a508c44f88bf2452305e1d794029673199459c4c1198221cf40d68bd1034a027c1658225182e17549408b10982f1cf46238d9a98231cf40d6842b17a2069404f82cb1f52089468e9499161d118e21584631a6234ec6929423113e22fc67a8c1126c9118e60b8d1b09ae34a42318cea982f1cf48bd8d1d0baa33a41da94710cca2c3a601d497035a10ac6018bd1293630bc60b8c3aa9371cf40d6842b17a2069404f82cb044a526c7d48c3329322ba2a4dcc2715ce52662ea9280980710ac6018c43181252646174c03980630cc60294991849300e39e949b0baa45ec60183b528e21994573549b8e7a45ec6135497835a526c6a781ad17a2027c6998d3d1a4e2c7426b9496a93710ac69e8d2719ee526626b8462a92f199461c4463876a13e444788c110f2234c9b2846322ee089404382830595525644d9422a9270a0ca4949d596ee2e840a189d4a9270c6c1ad549187160d62a47c50f1c3952361419176a91722a4432546da8da230aa32c23115c14eae2c1877294eb0da453a41ad8f2606b2818c5d30e7e40c27d8c31d0e9a21120d6cfb1035a4eaca329489278151963cb842b2756340c9c8828319fe341c684946522ed46ae309860d07be46aa9eac8d528ed4eaea4581ad1f624eaca4493d514ad522e0d68fb1275652249ea8a6ca91350dc21e93910ade1ccc39b8f7506ae1844177846907be0a8c0da948100464aaaa43c7351ee95216079830f018e07f29d5d3ab035a1e5ca41cb9306ca2ff29d5c1ad275650ac9d593d51f6250dc21e81ad08564fec52b93910ade0a0c269873722ee0d5c46b82ef111a0a8c00e802329024aaca4281b2a7f70d945c553ab9f6206b43cd8bf5087a10ac3af8bff17e604ec9c8856f17de0a0c7c393ab09a61cbc39985830ca6195c9fd864917ed520604a81b5290606daa3dd47b17fd3ec67d8939094cf0d945334a5786ca295a95bc3a9256d51fe338945528fb192c477871ca62b00ac00f9314a8ef176c35a8688a8d74e6c9c7c0cb019247061c58f909f6306b47d891c1271e507e1b28b82a71f06b49c79397271a29bc0da81b7030a04da8e0c367035a3ec41b48b6294c30d945304fb1a7aa06b49c78fb1271a0a0c21591c1283e50ae1b28b8ea83f0d945c08b8b283e295a8e0c13b2381507e1da9177036e235c2b78111111a134c27f53d5835a4ebe1b3939586d22d829c7c02700524e527d8d3971f6200ac98ac3ab073a4cda7d8c44d1ebe08841098ee18cfa1832622c04d014506b63cb81ad275e4f52608c231163506b63c981ac8d0b195c7d841ad8d0a4ebc98a81ad0f362a8a342d3af262a50e460893af262a507c770938f27ce06b45578aad14da292c39e876511fe20ec53f833f063a1a1454f8c4507160d543988327065214dca35813d28562a9a770c0bd01960c2c22682c9003e028a342cf330e7a13542c1884525f61a1477041ada83e4ebca3b836708562fac5718bc5067e3cb448081ad075e19f4946861317ee4ddc9d3547b8d6a2fdaa0fd3af262a50e49d79315283e5182a3bc36717f9507e9d79315283e0d9c5ff8bf517d617541da93ad28e1507e5528aaf153617541da941f28e317f479e903aa8db2244280482f905e1a3a608c7930f2e30429ead315278130469d78c1127a9506633e92970c16184c1d5823d00594f5698a9438982350649d793d505260a0c98a842b286e51ac1b38aad154e176c39f8c10a8d7178c338860d0c1608f41ce8f5f089951562f186710c194f56a0c93af262a0a4c141842b286e4edc5ff8bfd27aa2fdc2f18671287b4a5c305543789e615baa1ac23123d54a9e95384f8a85f123422641ad90ea222c0d65419a75e4c549e0941905064ebc98a842b28720d9c5528a9b22ee235c45f9365285b08c4525541b876a3de2a0cc42b275e4c5414193c117d62fd45368bf9076a45dc46b88db111a21ec0d6c501035a118aa08c75b0c8d47065f58bf517de2fe41da917709aa4702a04c6651491) (ReplayFast.packedGroup 6 0x489e0d981b701ce081245ad2270e8622d2913cc7118d631bc63d8c79154712a491348b586ca50ac55188b5170d489e21688eca447489c239519f891a114a8cec2e505454246220877d0f0a49649fb8f90a07f0eb40164f398e6e1ccc7ba91bc97572eac7c2842117792eae4a5903f237a3ce422945538aa613942b9935b092e2eac284812f173236ae2d78521171a3dcc39a933697570f6c5d4c39d08992e5e35392fa971b0c9c2f48738934b10b495445538aa6300a476c5791b563c9a2a9c3d50aa522be993903a8aa73ea4476917b0aa615f45c68365285622bc4d248b5885a2e02457cf85172e128c45888b5115e23543d78f3317221a9c3b987790e021c7c1b686530d16182c14194b2972f467c7c24b8d8f2e46fa476c55322f62e34476919d06ca2ea45d58b970d4e12a4a48858321224bea8cec365285626965c0842d28d523b62a9917b171a3e1423984a301363df48ce88ed06ca2eaa476c73d0d4e23b45ce87010ca6182c2f189a517853df639e857d1e433df43b24b8d97a252bca158b8d1f5139f62c18d0a971b15f41b28b81171a10b49444bd19f0a1c545de4bc38e6617a42f3921f0a112ef630594870c2523ce479870091db45e44764bad8b124bea5d3d22320752e76356865b0e01154e2a984970b5a2e6606381db1f21275611f860e8aa750ac481842b26b635648bd8365175a14f4a23844f08a20324246849907520e7433985090aa6441c5ce8bc3175e2e844ea8b990af212a473e4b9d977a2e745e88ba6977b15f4954928917792eb61b28b9506ca45ec9ad942b120651d45d68bab0d4e51dc2278b97091a12642548f210b06524629d8b9ca8ef10ac1ed894b0c16194c81d890111aa51dc9468ba6a8eb10aca35d2a91721511e1ed944592965112a11c5831e69506626d858923ea158a9f5c3d525194f4e10b823ea78704440ef81b2a36b46d481953a989ae51ba044c4a9011211829cac3ab0c154e3ea44946aa477227c44b8f8ca3bb0e74228519d86ca2ea28c2c897113d40fe28480cb017e10ec2468475009602843ce81291ebe49643bf8f9092971cd42f48f7292071e6c346894b207e1a3469687930d1a529c690868d1a92529c2278451073a0ea401480c91ab21a340d2842b0e7a50e4284812d0eca2404481889d247646143989426a07f1a345fc903f23ba1a34a15503fa8721a363cb868c98b315f481f4ad9846608c456c4bd18b064a22346c79b0f26529c8ce8451073a0eac015844f0932032c3468d5908562f446178c3b18b215f49448c4b295e514c6218bd90e621d6c6108f271142228c469891d22ee47dc7d34bd1a94e1a348ce8451073a0ea400f844f091a02fc6ac81a508562f44284812d1a4a353c9c78d31293a35029c7c6791fd610a28cec68d17fa2f448ee919ca3bf0a4c1ad51dda93e06928cec68d237d36ce2f7873897a31a34a234aa1846608c456f499f8b1215f46c8468d8f262a84a53868d08a200ac2278499091a3564215899f17fe4f4c5fb86791b661c724cfc99f1542529c3468451005200ac5ea941917e9267e55094a70d1a11441d5802b089e126406480cb1ab210ac98a82a317ea2ffc9e9942317ed1a363c994a70d1a00ac22980cb0192267c1499490933f529c346802b271e114a346c1a5294e2f44346809f28ea467423a91df27851a360d294a717aa2f448ee8f290d1a52842298029133d36ce130864a97a3069455094a717aa2f446d984c117ea2ffc8d28f2908564f4c39e85d517ee4e54234919ca72b3e6c5ea8d5908561424094802d07564ca435186d70d124fac7c853299ee61cc432894531f0e0bcc1ac51a581360f7423a4f7386b63dcc1ab4db397aa0f6c99493151b6611d4229809b29412f469ca8aa18f262a82551c76512020d9444e8b89170e3c9c5c24aa18f36529c55084510756113c24c80c9019635640d2842b17a2175455193a90e7a4f4c8d2802b11aa45dc1419423113a347c793853b1a214ea69d494138e8631fa9d4d0b716392f46a538aa108a20e741d5844f093212340658bd51ab210ac5e89413005200ac21594ab0e7a1d94480890311aa51dc1d580290056506468e8d35275248eaa55d4191a792f466998d2928fe2f443055413a62a4fea550c793154217dc0d294a706ce504ca5591dd013e1a3489c82caa9570f3c6ac842b18064f4c2608475285219e42148551219d2a8e2ea8d330e7a52aa550c79b0f2606941b394a715422a8ca4fc68d27864f7e1e792f695474fec2159329293e300c7d4917b0afa0d949448b8c95432a845528aaf154615f4994949f154e4f5452589190cbe4f7aa3ac3db28e936ce98a8db30d2152d62c48d8ca9671cd41aa54b1845e2bcaa57c5e30ce2182aa56c22d168552ae85b8b10a953126438e54a7a6b60692a51c4e5293701540288508a47715f448c81ada36a3eca0d2c1a5035a340a7e5c6b528ee3f2c91d41ad8f2e06b2348c691054506b63c981a5035a10aca4d879b19f6342467e857d294e4ca4a4f94a2a94f3564215844f091a1264a3f94a3a5123402994c48d0b56114c1d59328a93f35642f1867128fe182c24c83cb08a552762be9288a9371e6c0d2949b035a5274a4f8d091a0e1cf426094a2a94b3df481d54a3834a4f041b28b8325ee0ebc58586652455528606580c9087600b41c5832906a948ae9158834a93f))) (q (ReplayFast.packedGroup 6 0x2fd29edc42d076a412444788d3291a0d6a9e1cfa917e148eea158bf8a2fb136c2bc923b209930ee1d2840091870ed44614bd3836606d44a5c04b026d252617a92be8aa7015411f44d3817e16ba1efc4d307be1da44a443df89a60f7c3c8894b0aa62f4c5cc8c3a9e6f3cdc3b251798e8245f21efd17907bd4e7624f85a8a73704340ad52dfa5be16da8c2d1851e4d2106215884092a713b41f983ac87bf254c1ef8bf892a7254c1ef8bf0a62b0bfc587495392a60f7c5f94953a62a0f44a228952a62b254c1ef93150f2e2fea9cbc497089d4e3e246844ea5231a9c5d3515f81a61f148af519d8b0651228bcc79109a50f7e269879107bd43b66438c03809e06da5dec4db0af23e321efc4d30aa62ef41ef8bd30aee376487643df977a45ec2698365180650ac5c383df170210b4954879717212ace1d7904887bf24fc1ef8ab307a2182a628c4a90e0930ee5e887370ae6125c226801f073a30ea5e8c35b23b20d5a5dec67f09a52eae00e802717a12556948891692930f445de44fd89fa2e22348c2110c9913f617f8b1089a745e45fe855312a62524628917912964e3c8ce936d18622fb4269857717f62fac2548bab0b6e194c5f788b109aa222c27d84f902220ebc64381b7009a183a269c94b0ade4e442b884d309e24e6c9cb80c512aa43b434881110ca60ebc27e538fa2f22fca8dfc6a70e921dca8bcd179237d4cde24b844ca2f3254c4a48553233a4db43c9917b283e0d945c08b91170a12a43a0876522f22404459888b0b764f0c8f4519d92a625243ce8c51929619f48e48c5107b20f1c39b832706523d7c226857297a74e3c2b84955990e06dc026804f0c21254e4a9895517e12e765ce922128b925564a98bfd1292254c8ce8bf30aa62fe45f68beb085a1e4c4aa889f111a41245fd83af28c64a345fb4955885a1e4c26b8f270ac615dc4a5895517f6518c5fb875717de0fec32685471f0e0d6c1ac873706520e04a1349558ca619d45fd895528c61d0c5e9531b8bc632828cec94912a6154c5f98bf917da467439a8bff266e0ebc8e4931aa66f41245f58889085a52528cec94912a6467498dcbfb262b2ffc4d28beaa33b19f46285107823a3e82876cc51177a0c9c194929692a7254c8df5091a8223ce617a8ff292a7254c7d44f1f842646724a9c94912a645ec1b28f1f1e72227c8bc874316e53ce61b2942b085a3c9c5b98b850e8631042a389ce9e3f0d945c04dab8f3e21541de4ca187f65042643c1b3036e039c0524c5192963dd43064c4b885a5162559c5e90bce511a4a9c553283d25264a98ab326da0f444a98ab312920f7c3488c3b0e6a17a41aa94470f0a4c6261dd0ed0c2130bea0f8bec98431d0c39f8c869813026c9ed43df803e026c1ef9222980f0bfc5d34c01864e0d5227ed31b09f92f5618e8743066d2ace3ce83d115652f4609b895095672ef49fc8715013611b498a8691180e0d6a4a9c55312a62f445ea878506ae1cdc39a83290ae6424404d83df156606da5eac9530aa62f445cc85af07a2124421e846c97a352242b84bc7892e16ba4a9c3d112a52e3645a83548533008c111829901992a8e2c18f9293cb03d47da4953954625244a98bd508da008c4f24953a446254c04d87310efe1a441aa4aa38aa6169c4ed879c93cb108430587351ee5254e911895301362e34a2349db834a42fa4eac73d0e861cfc65046918d22030c14c944692a71ccc39b8f750c212526015801f0bce4cda2a9c3d512921e444a487930aa6254c272935b0b3e16842cd85090aee15cc8838129025a04bc848844d0056179c7b9831b24b20db43c68aa313aa194c210867513b631445ec8c55181230844f28c4b0d4a12a40a18e7e93b730c44ed8bab8ec2242445b85b709522fea4edcc0113b64e745e34aa3983630ec5e7939d13bd254e29d895292ab1d84480890717f221d43d78beb095210b4383846105762d824a9cbab12921e4c2a98c2f17e62a8c4a487930aa630c45e88509025e04a43c98dab0ca6196c4a9895517ee183c3ab8217005a0fd432383ad0dce113a6d5c76112022fe444e8bef17e23c9c2168bea985f25243c9855317562fcc6d58aa398a230bc62a8c09154630826d5c7370e6630c46d586531eea183a6d5c76112022fec5fc88d51eea0d6c30782830cea2fdc627c5db0d4a1a2a618c7430e822f2a5d5cf39175625264a484e526b614242b98b99025e125c6d549498a9e2522616cc1f186215e46114c1f8b0615f460c49498a762522603c735064e4cda5e8cbd728ae307c6038c2d250e313a5e1c42d2831254e0318069017203144a949558bd2179c2f18bc31ebe100403180b912a713442144951a44e0d5c4a7c1d303652536333865f189125263ce85a70aa652bc5e8867d0c161ccc2f485e70a121144094812f005a3d7c061894d12aa25244a9894f12a21bd42be86b5085a3c7a5e8c90317a1154e1ea8552a8d722d41ab5447916a3dca9fbc0bf0b5122d619383290059154e2a988b509ca4d6c2d085090ae604a4096812f21221e1492c538d8eca4c9e3a1874118dd49667c88359017a4e3410281b4916b154c8bd879324b222d429e9326916b154c3c9925922f614ec45a91bea4b349642a98791175714240978793175549662a9879124b14c9e1b2942b170e2e045c88aa3170949668df85530f26138c79c88b522f5) (q (ReplayFast.packedGroup 6 0x16244ed4f8b93aa1d826c3c4d709aa361a6b4c2e907152eae3cd80a4971f199458c4add89ae135468549db89b63e2a4e6c5910275227e45e944a8f6b48a4824453f8a7e520a217c747085e1dca3bcc7470e92323a342c7c5012114fe3cc80a487bf0d9456e42b1817e16c214cc38106ad088626b84db1ad106963ca80a5a7f645ec052942b17f20296158853b034a0ac4052829904420f7c5c78b8287bf0d94110cb61034a0ac4052822105320c6ca4985d518221cf42be93fd17f62fb426b928111b24a2c216889f075e276c5f540a5814a0f7a158c685034a0a64158853f0ef230c42ea831b29262fbc26d94708ef327345b3453f8a7e1a1615882990baa1ed47d4453f84420ac414c85d5034a0c6c6168bed18224ff45fd8b6129261de45f58c312926135c46c928b113e4c7a158c1a507be1cdca43856f0b3e15cc5d5812d0562168414c873106360d945c2893f16e6273ca0c814324b20db493442b1834a1cdca438299186206941ef87370ade167c2b98bab025a10ac2d08299064e1cd43988945283249649f3878d26522fdc32b8685245e240446a917705622d82052c53f06520c9c39b935b0ae64db42ce8f91238204bc06180bd005a081422080a503692eae28481b708d24e7a5ccc75b0e722d7e2f6935896930f3c85f4ae18b1206b20d2c1a522f5244e3328b4891870f24284442fa06a14520d2c1a5285610ba0d2c42f053206942ea873d216e118e1b28ad6834b118c29d842f034a0a642ea87b586ca2e1426d822916e50ab635382ac835b23fc79981ac885f2fe43da853b034a0a6421784628d771cf4489442f8afa4ff439e8bed1286251c5fd928127b610bc5f588c31162245c2db85b91f661dcc0e080e10d76421a461cbed09ae222c44e931f09f11ed60d282991862230c3da8ae0939b2d945af857909b63cb447f8909112a22dc7c685b91f4a2732570cbff178a30c45f7857909b61e4c5fd86610ec223fc2a888951f1a2762461c29908c630c43dacbef0f6a46d22b2c8c30bfd152616a80e31f8d06965d5876f0a9206943c58fa8834b15242b2854917561dbc0d28fa88a932eac3b7854917e21e2e3c5813a8a932b845d5876f17e206962a48bd1173215c40d2879c9757118c5d5937f24ae3ea29bfcbab08c615962b28fa89757118c5d58bf124af4d6c9b6878a9757118c570c56517e11e2e2ce8bd08acb0d5c272935b290e1e2c92b446385320884231937f15c22eac2b2537fa6fe0d94a588564a6ff19941b28af2a63f0ebc4edc4c113b611b42bb91bf8856158a570c66515c1166618e874911b10f7e11087370652521c2b785730b3216748e080c3017a46fc8e9844d003e321c05281850369088611083df17160f7c110836517e93cf682184ae844308849b68c2f05323cf498f53498cc22e4298fcb61171f2e3c5c38b730baa135c11442ad8cc20ab2984c6611ee93cf61b282991e7a3dd63c98bfa9e7b2f143a18bf90cc248bc1178ae2981f214c3e148c391824c7a156c2ad11d622f446a9279056252322b2cf3d0ecd10c607186fd05ae3f12114c743292d08868bd8221185e0a643c9822906ca2e145c78b910e821984a278235865e48ba114cb6112862fe45fd8c3117de2fc433084d50af24dfc9178761085e10c4158823504520adc480890711fe227446a87af112a1594a4687070a2a1aac2569348844330bc14c879304420d945c28b8f16e62e443a084d50baa0c74330930884432fe45fd8c3117de175433084d50ec2230c4808beb11ee0c6c11042998a92520a110cc0f28ca3dd41ad83571ee63e1c1c0801d0442520414c4f3d9e7a49e2989c3b52625513e3b28901111647a427d84d71a1548a6a279228a8331394a0c94758ae63e6ca3b5465804e3dca8fbc09b037145ee8bd8bf2a3a71104a3a88b4a37f08145e945498a9245ec2a48bf2a21f43140de80e1221d307e18e874f11b120de3318836975751945b848a3a1860d9460f477986ca2fe45f785d5085a1d1c26d8f27113e228445188d911a6247418d868f23ee40ca2a4c3df27f21e5ca2b87790a9252443bc9489237e2e1c5c785d50a7a2e0c5d58b72a37f5254a4487792922524c8e985d517560d945e24bab89ae13d42be8749237e245c47b831b175552561b28bf8a3a714f461742ad8baa1c0c15682b723a65232a2bd45717f5524e1b28bf0a3db47b42dc4779a7f61e44a44949129261e5c3bc836d06ae0c6c73e836516e62e145c88b87171e1d24a4e47798f225224a4894930f2e1de2861c57d21851de6a2b942b1cfa17543538779122e246446a948d05060d6c18d836516e62e145c3874909b62362a49cc2d0f2e524c1b68357063652545f88bf9178a2fec5f7949d8baa46fc26d9262a92730b43cb949317f152563a387491795524e2ea8bf1178a2fec5f787491f4e1a9c26d891711aa23dca49948c943b15f42c18a1c9cfb15f473e54918f2230427c8c1b3244e031c0e98f90a7db4fb4a46c5d50d15495e92b8f72a9131e442a294870e6e13942ac8baaa90f15bc2b98b99178d51de22088b4a8eb04aca2cc09b036d515e1b28b90a88f176c3a686a5288b093c3115419981e3dcc1ad8357003a008c01382ef24b60e0406684e52901303e2cf843d0ae12eae5d58f72896f12dc60749e193c21a22869c06921a54fee1ef93f888bf10b422f53f9a7f6) (ReplayFast.packedGroup 6 0x4d1a76ec05f1db941ae171906aa4ff021493f4ffd80ba3ff28acc1c122b14c1e02e9306a97b06fc9cf515582ce4b6c7b188fb002600148aa54bb917a180aa5cc0f520591b6e14783588db31b6436d54b785d648d2a58c57d1f4d52ae06380c90de10ffe1ff86d5282152a63978731021d054e45a802d024e13bc0a954a78bce0f3430554a18fe21ee2a4fc6410e71527626b84fea933076c1c45259916a3ca492c802ca92f17a411d860ca92b2b1c1535493824e06da6b2c99f1aca3682a48cec704da37baa44c5e91dc1054e0a9810e9c8b0b2c166830b054d37962be81ac9baf37946f18e451bad521e1ed8474a9030f342738508a8f71b2c34e53cf8eb64f3a02bc12b00ad51de2d6947583b60d5aa38c4b92951519624885aea89f0d7c657544b8e3611c29fec0cb27f950ae17282eb0d392ede2f2860d176e506602a860aa7fb02fc18750f9807a43e29fdc213054945b6013916ca7b7226c2b34e7f873a00b2732ce7f0b6a39929cfc0fd02994dfe343828aa6b30ea4225453f8bca14fa7c8c7370e6a3e42158c0bb05614d0e1798262a6532f1c2b9531f85ee1bd2975c1b303a2043a923c50f248d4b9e220846ca5cb13cc2b792d5a66e15ca6b6c221293235b2940c59d0add49ae39892e511694966094810f036605ec4a852578e7a49ac7d65229806601c28e0d1c115e937fe6ff8de725ce3ab2661cc0d06be330a7cfc10d0e713c4e8248b409e1f0aa46084ed79e263c3a5dbc5e50d4241643064baf817a02fc37a4ba1976e2ebc2bc8ba09bff3e7c76b453f8a7e1a726f0cde10a1e37fa8e0c37115f946d617a82629e6f1cf479b50ef8e7a4d0a6c4ccbd06e231f26b2c5831b11287e6b28a1ea04f51ec5fc4f139e261dc4779501389f2412426a8d809f3f09dc1358de89f1f37ec77582711da535ae09381f1036130c66188ae29acf07c40ee4a2d813e11c250fcd670b1235aa50eca1d145a162450f4a37946e15e45154ed79d864b9c6f64daf80a604da61fcc1517f92fa6692857d1a612f365e68bfe907f20fc48c4bd7820e042439c47798e7a1de24f3c0bf019208124aac1d50b5d07d60fa8c3e91cf308c76182751bd915360da8185036d14fe01285e50d421264473860b0c1a0e7402a823b0a7e1b2c36887970a9a112c38882c912aa024c01680cd09e615bc2ce81d513cd2556975894491e7263c49b865f1301153638892988a7f1794473860d0476182c02a86a1073a0ebc29f849908561a8c012854d088a2f5c3ce8daf0de63d1c877895505ea0b24043856f0aee23cc5f48ed720723e3c3a48773122e21d41af88e519553e3e63b865d15e93b5e6a68b1d0cba350a5f4cd2b1a5e197458848f3986a3b5c7c788f318d62c246778be919553e3e63d8d3f163232ec5f4c37117d13b5e6a688f319ed36be2f287530dc24b9439c802d020e4b540db856f03aa45ba4aac53f0bca1a84473860b0a9a111424c842b0d463d1c164808717e625545fd8ae30cba2fda5f4c24f1dad25565fd88f317d515361ce849908964b1494c82eb0a99239e4aa82c70e1a239a4aac53f0c12255499094af0f3925562f286a10932404c29f86d112a923ce25488f323012f6e1079026968f2d1c1278dae8a7f1e6c473853f013e4a641758f8f062d239e16582c70126164617583168a7f00941c2879b0f321794350849903361a0c11d823d067e14fc305839d08962f5c2c888e70dc23fcc5ed8be9207230543338c3099c70d7c6714be997f62fa45fe4bdb85523b4c7718ef71dd6083c16f82c326c639041d08dfa97af126439784f3005a030c97286f291cf0be416480930bca1a8424c82a9004a1e6411d823d0a7e182c1ce844b067e1e6c34185910c2a1b847f98bd717b6239c6118c3186be2bf2611c27304fa37a2473ced31dc637ec13888e697b7155c7f54bd7867e0e145fe8bdb17ae2fa63338ae297af2fa462b8aef17ae0dc41398ec697b70e1477b8bff172b2f141b88bdc8a7f1e6c24c853f08922e54279802d018619d43794b95889212642f285910dc218b439c832b25aa00848ca45918f36126437980c3005a15bc2c885c713cf1d7496a87388a7f12642f2844b00520ea419587390c5a15043ae40258bca0a5c34e8025272242d41ac42ad83b60e2a012c9e70bca0a5c34e86a10932112c1ce860b0e12179414b869d0d4212644f3844b004a14fc8da82ac8a7f14fc2f282970d3a1a8424c89e708960e7430589558ed21e7229fc9e70a7e179414b86a10d3a1264225839d0c221e641ad831b0f2a08942e68d4f0d4631f45fe874906b206cc1b6811112aa1dd24f3c5e5052e1a7404f929905d61c442a6cb95062d14fe14b85e50d3a1a8424c844b07520e74305853f06b60c6c3ca86110ca6089401486a30b9a1d9c48088ff106220ec8e085090a721534088833106b230c41b6838713ce308c7cf8bdaa383155c5e9453f8bca0a5c350869d0932112c1ce860b0e12179414b86a10d3a126422580250a7e46d604982c9172b03cc0da453f8ebe179414b869d0d4212643ce82ad8dca03341c08358834b02943cd923b0a7e0ab40d285d5172a2d8439e90b715ad0ab60d28c11055a0d945fd50bf8e6e51d281ad3970d193ece63c8a030286344a6cbc73d0e82365a7d4c6570cc23122347c28308561a3a7d2c0bd01760e2a7c8c3ad11693e362ea868893b7))))) (q (q (q (ReplayFast.packedGroup 6 0x386aad4c45d08ae3862ad3c34f05194b3606e92cd29f95696015821d1dc20f8aad1c39123f5568600e80a2a4cf0344933559f809604e2a7ec45729f92c16576835f1609567617082750f9d44de0e28f631fe220040a69137032d566e82184b0ab3309a492f82caab2f122c7fb54f78d9653daacad001260e564e00983e8ab23379c75e8ed304da37ea6f3d59104ea09bc6f355919d5a09ec6f44f8fa6f6548c5aa48e791ce3e3aac5d58b137d563e39a869526a95636112934aab172c440f18a4aab132b8ca3c8b12ab0f100c3055585895216eaac1c4d7023213ea4f0c42d13c2158a456c7310e6a191a337c0310cde389c45687c09cdf3a740b38e6ea6e71cc49b955819c1217ec70a557f833e07aa850d00f07d536fe4338dbe9223244485092bc980f1a9c603557d805600a419555658bc65592abdc4db085a307c46b86889b671d5c6d9557994da2aac93a8a4aaaef0afc1ad529f88ea11c41d7842b253d52b614b8bb186520d6a4f5c29726960b2c07480a28a9b0f6c04f92f70a9a488c21094a68a9b0f6c97b809f26b606d42a689d783aa407a4d8c9d713d604844d84b6981fa07340a64ae995d230cc1178b6895b32b64a568bb0a14b4294a7050d7865e435a7e7cfcf0bf955d63db806eaae7429403a557190ba2152ab7c46b22d535e62e98fb09aef03748374d718426475a6b7cd731afa19546bc4a398cb619846b74a379ae2195c6bb4a1d943a28dc51c556d8bd61a72a22c74d288955ae7698e79066a3bdaab4c5eb0dba1a72ab3c0930599530e17c94c2aacb548c3285563875215ac22953cda39a4f32a5bc49f296d534622285708f670dc43a1865f29a21ecc81d5561893e125c8ad555f8eae1b7432454d1849e5342aaec54b07c507b62da81ecaab7016c06d82d1016d556628e92beaaaf008c00e8b8caa6754cc13b8302aaab1394a86554f8afa4bea7bfc7410af23dfa965c393086a4b2c1de554589b649caa3dc49f2a892d562f5947a95bf553c56f8b54a3a3119c02591d0aaa704242b744c5898a11b2aa8c6cb22b5553e0d38b54aa9b3bbc30e8ec6aa970b7c12d539388820eb283ec61d05be41f2910cd43196e0dc463b515789124e4a743c0370726116c8ab8e2781a201ca6dfc1c101c21f626dcc2f1054d36de6218ebd1dd609ac7694c43988609e41378ec298873ac41398eac96ab38cc0ce8e2695bf068c74348079696201c5a78b5b0caa2d52119cb4f15e208cc56f4b53845a08bc6214b4da4421c1a5a5cdb716a62d3432d8b4a96a7195c3308b529b6f197c33286671b6d201e4038dbf0cba36e2403c6590cc6372201dc03b0572201c9915533806a54caaa4c27d00ed551e01a8070aa8b0bdc3785543804e04c2aa0c031011554fe080814caa7b2f5c098553b8202065aa9cc55d2a6f125c9615073837e059ca654303a0e60c0a7eec2d51fb954d63158738aa6709dc037553184ea18743d0552f873212041f5552d806201c2a95c10d02bd2ea62468ba8aa5307640ae552781060204712552585a20c229a9c85b0f993e46023860b04892b263cb9353062d2a0e7c88354949f2a0c527824f1591548e10c82ed1fe55486913813783a206ca022c045026d547e24a83a30801547630d92d3102a22b4335551ba2e20faca8cc00f002a0922a8bd4fb0ae615bc3079515873a4cdaa89c48b08fe16daa88c48b0d91543e02e805f067554362228572aa1704140ad550985ea099aa83c1d702b9541644592dca1af1cfc86b550381b63b6c03955018af216e23d8c7b11ef153fe47f8f30a9fb11e425854fb8e6615bc2b983ab266d498e9318776a9f333541b88c96a9ef17ac324454988fa073c2a454f5889215b2a79c6a72987175446088d3298617faa26d44d0d11475e02a8e7e9163119c8eb47739162245c2db86f90ee53f9e032946a8003020400080051fcd53c62af8e8aa9df187c30d8f06a9db22f44458603065e13faa75c29d051e02923e9c05b0fa553a601980ff033a0364a73c197294201c2a72c45726a1538e078806303b642aaa70c48107320fa29d9c6972765537e2f2869c9097212c4b850e38f223762425cdd90f22212c4924e4381b601ca425cdd90ede256c2ad814312f2030405c806700ca018c10283411c8625147308ddd1cd20444283831d03c2079c738898f006e3cc4934835f12020b7c41883790662212c13690e2a99b1ef40384dd99bb225c4a66875f067d537642c83bca99b031406085af12b625e479888ff1e66264c0338583299a40caa6dc5eb232137664b8898f12f237642c189928f5b1d1c3d69032a99b5334768517f8e621cbc8bf856e86ef02dc4268376a9b303f426f8514a9af094c311437786be0ddaa6ac42b0d35534e34b844c8207040c07e84faa9a30c8c19b54cf89aa144aa66c065066a39daa65c0d903d2408e8118070a9930f548e454c78eb201a403284eb0b3614daa62c661287e48869108762a40b4814039490b863a242c19d5265a4ca1d828f5c8bd11aa47aca61d48d044a0a0c16352ffa5fe3eb26f5c2f9044a09ac6f554438ba6245c48c891b117a232c3d79442a6574cac30854b3a3220a5ca594c078cce301aa60c71105994b6e23d92daa3f30b5c8fc437d838e0df2a5ec163297952fe04f847294f71a5c53d4f5983b63d62991c0d5264505c60828170a1d3209c874534780ba) (q (ReplayFast.packedGroup 6 0x385c8b2850b2bf20b6c16e8e131c4218ec32095fb1c06143c85a8e1cabf7057c7cfc10b1f3d57e602d90291171424e07b8e1b006a571430a82250f6e1efc7f688a92126382c32186371c42387c13d86f90cd61014ac05093841a0b6413682569b7f03bc6ea80f31c0e03dc70d80cf017a36fc70590932bf2098a849c0cf01de375407b8e1b01e6381c6df8e0b017a424c70b95fb04c5424e0798e0701de37540b381bf0106016c07b8e1b019e02fc05d91550a1e551c2858e1d0f6e1f043dd88b9110e577c16e8e131c4243f43c686f7212616baafdc0cf01de375407b8e1b01e6381c6df8e0b0436087401580bf0a361002afcc47908f611f470c8e171c3a14aca8f4dbf8106059c0df82d904da3fdc327847d08fe384c6df8e1cabef05840b395f582ae380aaf9c50b0a1e5722af8c1c91c0957be42e8f3b04d2385c30a83eea10311f484055ed8816386a8fcc4bb23f211fc70d51f985ae16cc25d8e1b0dfa12cc8fc86c2abd7076c3c6869721e957a67df8e08abcf1a0c15355e5884e387aaf1c06301de0332af0c1c105aa22e2aefc08305b62182aeec1791c2112d605580b308f611e423e847f1c2e386470e8e212a3e52dc25a8e0ea1370b4c16c8e0f21363832aedc4930f1a16f42d755d982fe4192aebc1d902b157561f5861d1c3d574e707827701c60b5c37e8269060a57461558e0cab9f03b490d8dd504ee573601a95c4ab9709ec01a9168ab93057c70155c78432084416555bd9c1a382470782c5055609e456d548fa21a523a413c487104e3872a45c3490719446617481d32231469e1c88e14a15307448544669872211ec33495c30bf6383c07186ff2916187470582f52b7a0fa4ae384991c3253f48d394e4ab8f03b403190b3019a380c0ea948eab7b17ec020839110be211ca728e1910ce1f0443288a92b8a375433495c30932383c37f95bd0cd5571606e8072ab7b1864710861d1c160bd403388670f82403c23d806101c64574ade8dd501da03340dd81d310c20b54709548ba9160faaae1c66905d603b438883168cd3107470a8391031a3884183861923f61be47078865218222a4ac086690ebe0d1c70855c181c61bfc25955bf883a3852adec615010a38640418e0d060e388417884992b771a5c37a879322cd56e6155826b060920b641688f4a917522c335482185ba0a2c41086c2ab6f125cab155b587320e4c70b84091c29567602f87d9049221c400a8438a623020c988554baa96037c7038f511c21552e2128e1f0df60b84ad9954b2b3956ce13982711c3e3754ad884251c3556c61838e1f23b256be2138dd4aa97187c244900f101e0fac00a92d0a9c7064470851d981c60b841389156a20338545d4c4651751209e23d94e31c351b06053861b04e6405440a88510d821a1caa58e1888631bec30d827305a6017c104800d002a001c1078e0d05de0a8c15483051c0a209c80787bb23f601cc70b8dd50862387424581c91ee510c603482ef0936076ca7192091c3603b423f8431037a381a360c6fb0c360b4c88086c109161dbc70e81db2b5e083c8ec8e0cab5f1bec30d827305a6095c407959d904e0c227c4c0811c093dce169805f04921f5c7e28209041e233c1548e0d0d863e2434183531ee5563e30d8fd32b39552e0dd80b3229a128caa5921b2052381aaa5c49500d21bec30d827305a648247069015102a3fb442887b70d861a0c9f384651c2a45742078dd4a43b071c70251f9919e22128a6ce1b060e385c0dd8e05037a07140e48e071c063874298817b02b93e1e70d861505a63f4c03582f90f9e11ec23f847d1c2e388470e8069096a381c07c910d1c264c9470181d91f0d3f4e001800d228912d60ea849b00d212d47e980cca0f3021423c87ce9fa718bc70f80ed1baa190c70582730c2a075483c8e131f0e380c20283351c2a552c7e9915c9f0f0fec7c3507987f6126c374c78d249912d63178e1f0c86382c13982d30c2a0bc437486e11c1a020c10790150492205444381d509360fec2d785b30b8a386c37f8479096a386422a93e69f0f057c296810b0c713d262cb8e10905b0e4470a83070836387a183c2d70dfa038c23d8061105a47e413e827304f237547088e0b1c123d447df8e071c26070418391fb071e003c1cc87d91e92421c70c88510b6a11548a68e1d0d064cda183c82d23f209e4704827d1baa38447a88e0704e6382c7df8e1303821bf407182d7060e0aa423d806110ca403c4678861229a020c3418f871c1920b630c82d70dfa038c23d8827104620b48078869110e47ec1f7914d0d8e41e4259838f0732160c34184551c324cdc70e514f83ae43ae875911f83023842864c2f70f1a563c98f495188f6122470d8e21221a1e3450c84c7229d165e0dd90291c0e43240bc810b02ba38140e481c71c3a384c90e80bd1f4a0e0c2cb8951040140a60de8e049b7f42d4710417382e6387c1378e09223e38420b9c4151c2e107c70a808305c2017c30f8489072205cc7038e112052384c21283eb1b7e386aad6c17d1c21391e37c86fb1c36383c17488fc8c4f18b43134adf96f20d845ee452f95be391a292cc7506e232d228dc5250a361ce2295c52b0a5e3eea6c4cd891a9d56ae2a38346ab5314d439c554589b627825bcc36506be2de29b5ccfb19ca551467c5301a6d627ba6f8d3011be1396ead48e5b08b6) (ReplayFast.packedGroup 6 0x1efc3dd881910563fcca9182090422383470481772bbe0a24707848b08fa0aa41898e210e26386a57ec0c7006a558a09ecdbf0279064631b8262827b380c09e819095ab037428cc47d0fa50b167068e091c1e0b141558ad4841b121cad34191818e3fcc70381d31c2638140ee821b043238341ae834f15f904f66ea81dd01b2059c0c88e2125ae084410c8e091c1a00d403787b70f7e1f84415820d1c2604f40bb8518841b06ec106948e8323375412d81dd032136fe0638ff3017600746df4677ab5a3faa0eec0c71fe6007405d8dbf018e099c0ee8e1f1baa02ec0638ff30422382413b8e0f1c220c5c33b833e9f77219cad341dd83ba375228cce1f2236383a12dc25b0a32381a12dc25b1c3e058406381671c063fdc70582672b863fcc31a851d1f753fde7fb825b1c3e059c70184111c2e03640dd805b03ae384c1718e050102218480790770836469c1f550778c3e41aa28ccff704b6387c06381d103aa074c7018e051c3a384c28c8e0b20ee036c06e95971c1d41de795850f20d7104470b425b9fee194c0b086a3018e096c70585191c063fcc13395c3043a149ca084ff7891211fc307d5ed1c2d096e30d827505c206ec12d8e0303a2381c06c958e84b70b840dd81671c0e07540e98e051c3a384c040833504b63ffc40a80db10a241ac707451982ce381c0ea8e1d091601740638ff701b603747078e1b20ee387c28c860f11be403cad395bd8816385aad3c50f07dd3fde0e98e1305c6075470e87710916381404081bb018e1f64428860f1c3e3fdcafc86c686fb0df47064ff7818e1bdc7a78e0f0dfa108470d460f83a6384c17181d51c3a1dc424580bb018e146436386f70df60c5c7074519818e57e20c8c6a30176031c7f9952304ce08447068e0901060b740c8860f0a3237520c8d5231c1a0b7404180c71fe60844704801d04ce02ec70881911baa04f47fb8e1f091218dc70b5597a0ee386a88dc0bb0c62446cab9c269059504f66ea80c7027a09ecab1d3811c1104f6ab9813d1c42375406c8e1303760324063805b11de382401a95091fe6548c03786150c82190c1048e0d0f6e1eec7dd8e1705b6577c40c9169090e386470e95630d06569c7025581a1123812ab9c13d1c42031c707934d9baa09f470982d501b24e0470480352a660aa41558e0d04323cec13482a31c2e185434b91691c3104f66ea80d9027a381286ad52301063832295c2bd062504f686a81bb1baa020409e8e170c3212243d381dda5ae09ec1088e08827b077c09e81dd0102435406486a31baa4b5c015821d042208642958e09080209ec3228ff71f761214b058e18a5af031c7f950d5818e0b7470682191fe51b0603480cd24120bcc1748e0d1c16383c041820f21aa036c36092d6a1270b8413a84770936123c24a86c71c3a386c70c80dd20f2161c259452d804e075c179821d043608448968e092c06055c23b803504f6142c0b090931c2e14b4ad450938c3255cc1f74db381ba1f4a307c1d303b6381cacb8e1c8a33086410882f30bde146470b86370812387c30795812b8e0c3cade4519803a062c7038feb0432383471082dd0106084417985ef004e18541f284891b660fbcb048e0303ae4d34b018635084a3eec70d851901c238740e19092ac13218c7b181610316381c0df948fa40e05326d9c0270a16580c701948f0a1e076c70e41458432383404182111c12380cb0482f30a1e38740ed82090c2a01ac1068e210912523c6d98e19028a386c90d80f71c0e383c13b8ff69b6702fc10c821b05e6076c2f7960b1b664d52b05c69d2ac5523e7048e030a1e38741048023003a033424884971c3638640a28dd51b7f538c7f541458732018401a908b20da217c0a287a2841b086470682111c12008c6df8643041a523c70b4dbf843238341088e090a1600ac01196071c2e143c70e849f221a1e340ed8dbf249a576c07c5609843238341088e090a1600ac01182dd1c4258148868e1d0a1e385c3219607893a1002b02c2dd1c420b44707820d1b7d572eae586152a11580e0eb815eab9702a4b008e0f11de572c704560185a257fea918e0cabfb072caef419183223faaafcc61504cd570e7f9802702b556feae2827b29cb23bc7044f5181e642ca564c479072610d2334c4151c3d062e2138e1f01da19a4708818b1ea2382413c8e0f15920d1a9e2c6ff29f9438670593c51c1e109c70f82730cd3109c70f818d0846438470d84131c1219a470b53c5884e387c2118e1b0826570c70b46698cd256fa95dc39329c9435630e861b1c2e4354710516585da383404182e71c1e0bd4710805d059e032c06380e308fe1bf43ec87d110a21fc4363876f0ee238742d8855d1c0a481c6efc34f033100460e5805d066a377c4309021101e004412e4ddf801600346ef50938a1618541fd8e1700c241ea814c2cf05ce0ba47058e13041e0cd43f3c25d0fce4aea7e2c6fd2789201628f8e1c841b020c3218e1700c218c470f80cf017e02ec05e820d1baa03c407695e31c36381c707847b0dfe0b44155827920523f12106c20d044a190c70b86311c3e185406780bf006a09ec03991690f6e1ee43df8e191032424c402882b1c1e0b4415591fd04720c1434195810dfe0e7470d84650899424e07b8e1b212611ec23f8e170c863882849c0f31c0e03dc70d80cf017600d430a80832126))) (q (ReplayFast.packedGroup 6 0x1ce2823c4390f4f0d24af340af815e3884244861501023d243d340ad859e009c7f980ac8de3009c7f94389a57a3862057c63b293d02b605482cf01f600a400d8021004e004470582e105be0b4c16c8e211c26383c70690931c3602b491c80cd2bc6381c6ea80af069222d4702838905464d8484b8e09208e1bc4377803504da38743c485b5213604342798e0308a6059c70c907529424af284dc615016a02a439c86391c2e45a49678e1908aa28621c4ce0b05b2383416f8e13015e00a4010801b116a02b41708e21004e004434a83891c3a10dc277941d0a66043a21bc78d2bd613cc2d843899c160b6470682e11c421a5c70c8683015e38141a480212126386c05a80fb0abe4af43fc8871087210dc1cc922504a7101470b40af9c16004416782df0706384a056ce0b05be384c167801104a60e241708e210932386424e8e170732127c70e80212126386c1698e0f016a02bc05680fb0052006c1a488b51c0a157c95e87f30ff2403c438843926ae1a0c70a93611c12082c00b80351baa107caea425385c2388424c8e19093a385c1cc849f1c3a00848498e1b05b238341698e0f016a02c405780ad059e03ec013876f0dc60a8c15382bd06923824702820b0abe4af43f987f9002e22ac01a858b1baa16d4129509385c238840088493213514b63c486950e71146e24c869324890876296821b043a146a296c02b0802547cb0380bf0936386471080852126382c20882191c1a0b741088e091c3a0df470f84131baa09ec01a8519039a073c701852d1c25424e042849b1c3a0df4104805f05c2104470f86f9212637540c58e072103070c84050938c360b8413a8257102a221c42890928fcf0b84287861f0fcd437e23f84891c3623f470b507b86fa01c282fc47f05c621827fbd21d1c25390e1388e429cb7385c72d86192bc9396e70b839108f60fac8078881204a1be4af24afd9c2a385c1c8847b00c20df4008849715fa38847fb8e071cb6018c07795e3212a42641748e0b1c1a384c30f81c12142577a72dc49715fa38847fb8e071c2e38546ea8e5b0c2a187c816d37b1c15396e23d837d1cb53fde70b847b1c2a0df4008818b01e6375484a85c11c16187c7628fd582c2081257ec4971c2e3854251801105d6578c214870d15fa3d3c7034afd8e1a004424b82eb2bc6375423d837d15fa185472dcec502c2059c70185232a512bf601b839108f601841be916721fa3834709808303820b6c43087d10f7641bc0b081671c064dec8328e0b01f64cc212dc2eb205907760bd901e82ef0b749bf413da60e0fa2008c1dd1c360df40088e17027a382c0bb847d1c3a07640ed81d51c06384c7028e07066a096c6ea8ff702ce422413a8f631c3e1ef457e417782ee375412dc0110343104c70b41779f12096c70381dd1c360df40bb813d1c1606ec72d8e1f04ea3fdc3e78e1d05be384c0eb92d71c06381490380770f7a068489b4e5b802241aa57ed06f109b101c70a425b83ba386c1be8177027a382c0dd90e103a2074c6ea8e031c0a481c709808105be0cd43e78ffd04e209d412d8e0f1c3e417c710437d81ba038457e42538316381a0bbc0111c2e05dc126c4131ba905de1be813d1c160b7c129824d1c264b5c7ea817686fb18540088e17027a382c0dd80c9018e10442028e1f1c2a09d48d380371c421f4c04180851c1a56ec70c401183ba386c09e8e0b00be06ec06480c708f6004470181d703b207447098e051c3a381c16f80810b6a038443080b71172403c426887d20f6375484084af0dee437c71091170c2a18743798e1f0ede106c70a80371cb61f4c8b3824f06f9445e3d083eb04ea0e4470f841b1c29437e0ee8e1b20f6375409e8e0b00be004470181d11c0e038423d8e05010206ec0eb8e1305be21843dd900f04b6187c038800907d541f601b8e14a0f7077470d847b0022380c7028081037604f4705805f03a2381c07081d71c260b7c430900f20f500460ee8e1b08f604f4705805f037641f470380e10022143c70e81db1c26381490382df066a02044308ffd201e059c6ea907b884e107470f90df1c2900460ee8e1b20fa381c070847b027a382c02f81bb1c0a020488b907b222e077470d907d1c0e004470981db1c3a16d423d80e122aa375409e8e0b0376032417082d91c42383420e83ef1c2a218c80788571102163425784b30ede396c37b93b2a22f077470d907d1c0e11ec07091551baa04f488b8e0a8023077470d907d1c0e11ec07091551baa04f470582df0022445e30e95e4a0fb077470d847b027a382c87081d503a637547028e1d1c2603742878f2a83bb07742118dd483bb077412cc4211c3d077609e8e0b222e077406c8e0703a2380c0ea8e1d03a6384cade833504ea1874287907d002a09620eed117027a382c13a81bb0816385c30e951b05be384c96b81dd1fab3f5403b52d783a6075c70381671c05469e13a82e12b1d446e92d82a6a22f04f4705827501563fdc70e84872b793fde09e8e0b037607640ed81d51c063fdc7095077854e114c1a491169fef4dc47034dbf81be036c57ece07031637520eec1bb03ae076c7019207266638720bbc1d303ae381cac08e02827b04f46df8dd4827b04f4063817702c2096c71082672b861904aac417795fa04f40e88e0701b2016c0ec8e1d1c0a075c70981dd037602ec063806f0f6e) (q (ReplayFast.packedGroup 6 0xe341a492bc899f008400887f5019a033c0f28e130de2382c02f8e050102043408580ad01f600a43c4878d0e7238740e48b3d1c32120c05b8ff10f964af21a6c7f50de2382c5ed8e1f20d6008400887f5019a033c0f28e130de2382c02f8e05010202b407d8029069a388430f95b30912383caf1923901ee37547038e1b037a02dc3eb906d22423fc44678e1906923e940cc876f0aba1b243418452869b1bc470587f517b6387c0108011019a0794709810d0216189c1a68e0d099e1bcc3868e0f04e256ba267c10b021a189c01480270f1214b439c82a30dde17d4186860505990d36014810b021a1fd40108011019a1bc47058bdb1c3e189c26780cf03ca384c02f8e05010202b407d8283103a1ce4437878d1c3a072405b8ff1069a386459ec69311c121be0089354903b1e249aa47f583ca384c3788e0b00be3814040810b015a03ec23b8f6f10de383440e87f51c2e411cad98e0f06b644823fac81d0de2382c7b7886f1c1a083c23b81e51c26017c7028081015a03ec24d8495093a387470c8e210392157c34387d90fea21c41a490092b6a375413891211c1d20763788e0b1ede21bc7068e05021a377c70b849b092a127470e85751c3238840e4855f0d0e207459e4ddf8de2382c7b7886f1c1a11dc02f8e05010202b407d8ddf208f388424f84991c3a38640e480b71fe20d361a692bc9bbf083c23b8e05015a4b4430f88152622219c0e48ddf1c3a0e6424b8e189edf00441be8e1b1ede375406c900783ba381a7b7c37d1e93108c70d486f9e9211dc05f86f11c16017c7028081015a02dc3eb88610fb23fc47e688cf201e21c43078e2110de125424b8e170c3e377c00a92d12b66383c7b78683200e1b0a7b7c027054e240c18b4ddf88ee0faa437ce05010202b423b86f11c16017c05b8ff10fb221c43078e2110c2403c07d80271c3220741538349257a21ba40ece191c4211dc04080ad00be1f644388861201e1a0c40e855f10df387424d8e170c3e0e641f5481d88ee10e41cc83931c2e1b362028e148c1f11dc07d8027093a127c24c8e171c3a38642af92bd0732411a0f2c6f11c16017c7028081021602b407d802706da071c0f281fb0c1e3fc43668477093a127c24c87d91c2e387470c88710abe4af41cc834f103a10e2366c60f1fe207940fd8e05038e0db43788e0b0102043408580ad004e004436686150c72189c70b8e1f17b63374706864510de1a0c34b8e1d1c32121c2af959c99bb071c05680fb0052083c1a79311202a0664240880d0aba386480b84530d060a325edc01104e609d470795e31ba921be32286950d2e1ce42b98cdc8d9b008400880cd0c1e3fc40f281fb1c0a071c1b686f11c16043408580fb0052009c2678bdb0d9a386443786451eba38342ae8dde8d9b00a40f28bdb1052385c0fd8e05010202b40e386f11c16017c085810d0042004406684cf0fb221c43eb881f06da03ec01383990d9a1914706820f20ae0da414446cd80be004434184390aba337439c86950d9933763c385330b612f6e0f281fb1c0a020405681c70de2382c02f8029021604340108011019a133c3ec88710c1e3fc41b680fb004e38745ed8e190abe4af41a78e0d0c8a1a54341873908720e6470b85352c0d2f6e702886f11c315bc229486f80be1a0c34b86cd97b63832267c4cf1c3a121c2418e171c32146eb03851b2b51133e00888291c2e11ec70d84cf09023862267c86f098e133c99b8a190d9a1ce429985ae905314c4b03460f83ca07ec70281c70de2382c02f8081021a042c05680b70c1e3874414847b08f2385c70c85310c72547a414c10b021a079470281c7010202b43788e0b00be07ec05b8021002211dc066860f1c3a20a4408836d004e386c85680f11c1e375413883090dee57b470b84811c3221bc30a90151c1a1a5c322486f8dde1bcc34987870e71183e23e84870c1d07ee0108011019e0df406684931c35079670281c706da1bc4705810b015a03ec0108027002238840fd80cf06fa033470d848f0922123470b8e1d1c32187c3b8855f03ca238443795111ede207634186451c1907961be8e1b092238742468e190abe02ac7f88857032e162c0cd85b303ca4e6470341fb9c4238140e386f11c16017c04080ad03f612ec430900f103a142c29392491c2d20767028081015a071c3788e0b00be12ec3ec88710fae233c66e8e1d103a187c30d8e171c3e547c2068e19080e386c2af93571c2920763b880ad00225444341881d02b9337670881812a5112ee085848b0912121470e8e171c323dc4a8f41fb9c421bc4705805f0042004430a8cdd0eb61d5c0ae881d03f611dc245847f1c3a386c25d85ae83f71a0c30a8e211c0a071c04080ad0fae02dc46788010d921dc470e956102c2071c0108011019a16bc2d981fb03de381a40ece05038e0db43788e0b00be042c05680270c8a3834107834f103a0a241468e1105521a1c0be8e191baa41d4988826d22da382266ec6151c4238140e3836d0de2382c02f8081021a042c05680fb0052006c01387390bd6178c3228e0d06ba083c1a7881d05120a3415486871c3241d405b93111fe20664121855d1c123d741178e1d0f1e1dc466e507580520084008847708fe113425b8e1a903b020405680fb103a405c7f887d103321224242855d1c2e356470c464586ae0a9a31ec63d0c8a) (ReplayFast.packedGroup 6 0x9d47e98ffe82f301b4701805d015a03ec014828d05ce0ba41728e0b1c2638340e5808302f221841be95ec851b01b470180ad01f6008400880cd2bc6033c0798dd51c0e059c0df814b1ffa0a267b180032999079686f92111c4105f617386f082f31f94407814f21ce4ad20b9d15d1c3d02be3fb884f066a4342036c0ad01f600a4085810d1c0a02040f2834d00da388417582f705e20bd47078e131c1a382c6df834f00be02bc0b98e171052387428d8e19257a120c7f441739c220604008815d03ca01b471082f51c1605cc1788e0d041e02b400d80bd05d6383c0bc82570c3a387c02f8e0505ee384c1a78dbf02160d741a68081021a03ec01382c502fa06643fb8ff1103e02dc144848705523874121853321f505f600d81e5017a01b471082f51c160bac7078e11015a05f46ea805f1b7e0d3470280810aba0a343dc87d1090211ec70c8e1b1c8616ac83e428d8aba07940368e2105d60bdc08582f106ba38147098e0d069e006c05e8e0f05ea382c0bc82c502e6384410780ad04ae187470f817d1baa032c0148027202e211c144828d05521a0c12184530bee182470c8e15073210b401b83bc82fb05f47f5417984e219dc6ea417383ca01b471082f51c16017c70282f71c260bc4706834f041e0bac7078dbf069a032c04080ad01f600a4406880f202e1fc4430828d033212043418430815f07940368e2105ea382c1788e0d041e0bac7078dbf05ee384c0658e05021a042c05686150c72189c70b8e1f04e63374409825680db0d340f28e050102043408580ad015e383c17282e71c1a382c242880d00da185480a81731baa09d470f81791ec2385a0bcce0b00be004424487d106fa03648038e1a80db121440681e5015e383c1738e0b00be38141748e1305ca38341a7820f02160d741a68081015a12ec3e884cf1c2e187c96881731c22375406c806d1c0e05e44f944cf83ca02bc70782e71c16017c1a68e05010202b424284bb0fa20df470d82e91c260b94706834f02160d7435180cb005210047b89173081a387470f87710c363382242ce0503ca02bc70782e91c260b94706834f05ce382c107834d019602b407d8029202e1fc414681990d061a1c218c55d08a63862057c10d0216009c2188e0b015e385c31e8264815f10c47058dbf090a3754013810b021a133c702810b021a02b401380af04c9133e13e8e1f04ca18d4a9a448583ca02f400d8676886310c413895b304e637543348e16886336fc1a681e51c0a020405684311c3a122c2428dd5096e385c267861b0cd1133e25b8e170316381c02f8dbf0fae20ac9888e0d05de384c80586fb0cd112de6df861f261a3824ad8954b1c3512161a6805f1c0a02040568861201e1f5c7e68011090a385c30f92d1002a001c1f88fc30a1605840ae4485869a381404080ad0fa6469c01b884d1c3d10c600890ea869b079406580bd1c0a043408580ad0052008405380b3039206f40e38e1d1c0e384c886818b24720bcc7108dd51c1e382c138834d22ae385a1a6c0110d8214c470f8f6108010796702810d021600a401080110fea03342678e21090a385c2188e0701ea3d4470781e5039238742988401229a3d8470f41e5804200443fa80cd0862381c90d84cf1c423d4470786fd08fe0d3406781e51c261bc47058e05010214d47b94431890a385c2188e19099e388401080110fea033406786f10a6a14b4245847f21be12ec83a8e1d1c36383c2f586830a6210348fc955f096e1334927452d9c0a06f429a84311c32133c710834d004200443fa80cd019e1bc4705805f010202b407d8029004e02dc3eb8ff1119e14b498886c91c1a1a0c83b4535890a385c2188e190c2a149ca8f452d9c0a06f404080ad004200443fa80cd019e1bc4705805f0fb2221c2428e17086238642678e2102161dbc29686150c361ab4a8f8e1f1ee2103470e90251c3514b63788e0b00be381404080ad004200443fa80cd019e1f5c46780b71fe2121470b84311c32133c710834d03ca384c086810b01f600a49888e0d071a0d240cc855d08a61a0c34c86c30e72391c29a8e1f0c661002242c4311c32133c710834d004200443fa80cd019e079470986f11c16017c7028081021a02b407d80290c3e12242fa8e07037a02dc3eb914f22e209247f888cf1c3a238400a868307e21b242c4876f29160662218c4cf1c420d3401080110fea033406781e51c261bc4705805f1c0a020405680fb004e1214296876f0862385c30f85f51c0e06f405b87d7229e4c447f888cf1c3a383495e87a70d9117d6067818b22ae3752218c52d0ede133c7108485069a008400887f5019a033c0f28e130de2382c02f8e05021a042c05680290bea100430a87570e7217ac3148e1f1c8e49fc36381bd11be381c4078f5104ae10c470745f58a5a1dbc2678e21090a008400887f5019a033c3788e0b00be3814040810b015a142c7b88e1d0392157c05b88570b1d14b62678e21090a008400887f5019a033c0f28e130de2382c02f8e050102042c05680fb0bea385c2968f71071a38741a481c91fd24af2296c4cf1c421214215802100221fd406680cf03ca384c3788e0b1c0a043405680fb0a5a43d470e44cf899e00440f2881d8716384a2fac02100221fd406680cf03ca384c3788e0b1c0a02b407d84810a5a453c70e452d80be02040e480b71fe2)))) (q (q (ReplayFast.packedGroup 6 0x120423d8e191c362544326870b27660a22126c1e51c420654709878d03f6383c0578021002236fc15380cd00da380c0e2808100ba02b407d802900361f443f8838d069222d40cc810f0aba13bc158419583f6383c0be8e0b00da380c19a819483f70794710817d1c1601b470181c50102053470b80ad01f6008400882eb03f60a9c06695e301e603dc6ea8e071c36059c23d92471ffa093470e42a783ca38840368e03038a02040a68e1700ba02b423b8499093e1f6470c8e1d10ce0b1212ec1e51c4201b470181c50102053470b805d015a383c6df82a70fb2219c12e8499093e386470e82c58732143c1f4425d9c1e01b4701817d1c16097419a8e13015e00a400d802100220b1414481e50f063882162c14d1c2e01b47018011295207947108e0f015e09740be8e0b066a384c1628e1d0a1e00840668dbf038a02b4040805d054e1f6445587d10fe203ec014837b0ede163c2ae855f1c321a5c229437b80222ebc1c6869706920e22162c021019a00a400d80270f1a4b1c864838d116a507421b835a854f01b4701817d1c16097419a8e131c1e02bc0f28e21029a385c014801b0042004423b84870902033470e8e190f1a4b1c34b8289871a22d49aa425d9c1e02bc0be8e0b029a385c0368e03004200440ca8e1304ba11dc23d8827019a486c6ea88f91c0d097670781951c2636fc0f28e2100da380c0e28081029a385c05680fb00224084285850f1c3a127c9a04195815e36fc0f28e2102fa382c0368e03038a02040a68e1700ba02b40108027002209743e887d71e560a240ca87f110d6213c285850f1c1a0d2470e860f054e033434186971c320e6421c855d05621dbc1bd425d829a385c0368e030042004423b847b019a386c078921b1baa4c9470340af9b7e0794710817d1c1601b470181c5029a385c07d80290022032c17b82f11c26383419a834f015e0a240cc8487090211ec2ae8e1d1c32386c22986e50b7a40aa0f2c17d1c1601b470181c50102053470b80ad0c3e12240f283a71c1e36fc25b825d1baa0cd41628e12874f0794065814d1c2e05f4705861f00da380c0e280fb00220b941748e0d1c26083c814834f066a1f9c285891504ba3874406837d0fe2386c99e819883cb053470b817d1c16187c0368e0301f6008400883a7019e0df40f280cd1c360cd4248848d1c26387470c87cb12210e9e0a68e17091205f4705861f00da380c0e2808100ba02b43eb87d91f9a219c12e83a71c1e56cc25b92d11baa005400383f102863f0a1d3c06d1c0605f4705825d066a384c0a68e1709120714056808100ba1f6443387d7119e1f443f8861f01f600a4008838b07061dbc1a486c70d92066437b86830aba4d8c6ea8317288202fc70d84532116386212ec14d1c2e12240368e03038a02b4040805d0fb2219c3eb8fcd02fa382c30f910304b907960a68e1700da380c07d80210022033c1be80cd1c3612442468e1d22c238620bec17d004e09920bec0271fea185470981e51c3e18c4315817c832b053470b806d1c0602040e280fb015a40842878e1d1ffa058402e87d10fe245640ca8e0703364172144c14d1c2e01b47018081038a03ec05690210a1e38747fe816100ba1f443f89111069e066c8ac905d1c0d05f60a68e171c4212240368e03038a020402e80ad01f600a4013801102fa383c6df8ff32a461f443eb87d9019638343f888cf10ce0d3c0cc855d0d3a114c70c83990d0e4af41f886c91c3a142c1d341e580da053432981e505ea1bc20f2d4a9115a191c399810e829b01b4701828d0299053e3db8076829b01b4701814f0512382c19a8e13082637540f2814d0c2a017405680290036008400882c5090a383c47e8e1b07160e0c1be876f116a10c413a826d1c3e38243178e211c0a02043eb88cf0d921a0c9b0443180da380c0a783351c2602b40a6861503ca104c6ea82c50022121470788fd1c360df42184485829a02b46df81e50c2a104c6ea82710863381404087ce858b0ba41778e0f1c1a36fc13893108513104c6ea81e5029a01b4701805d004e190c31b82612a463fcc7108e1f1c1e383417986fb1b7e09f470981cb24a620aca9241e5829e01b4701840b1c3611fc23e8e211c3a0794705824d866a05e685a8e12829b57b40148179080220141be806d1c06073423e824d005205e4200850b00da380c05680fb058a05341449000858b01b470181671c224864703417980da380c01380cb08ee126c247849d04c6387470d8e211c1607341be84131baa469c1ae414f80da380c02e80ad029e11dc24d8495091e127470e8e191c3638840e6808506fa1f6444384050822385470f86f929f905ce80f8e06829f053c7b187bd082637541628e0b02f2383c202841102e638520f2c02708fe4e847104179804e00440bc82e703c90b162098dd5029e3d8c3de87e91f9a02b41a682c51c1e02ac0bc42c5815a0b1413a835d8822387a162c2c500e50d361388e43058b001c12a414f80da380c0a7828d838a38120a7c2c51c2601b470180ad01f600a4010814f0296142c20984011baa18540b38405081610447038e151c36387c91c803706fa12d414642c580da380c05680fb005200840e592b10296142c2008615082637540b38405081610447038e151c36387c25a803706fa05e4146c28d1c1e382c37f827d0c861f4c38e893a851b) (q (ReplayFast.packedGroup 6 0x82c04292d305c23f3429582488a3738442478e1b06fa383c13c806903ca062c6ea805b0022383404182d9202a203c7e6851b019a11dc24d87d71c3a14ae2cb92b91c05146e706808306fa062c6ea805b05d60ba47108e131fee417a25dc48f1c36383c13c80690342387c0c58dd50022426425d935f092a1bdc70a8e1909df00dc966448f9c1e068470f840d04f3068412c8e171c3611ec0c58dd506fa09e40f281a11c3e016c0108011212a382c24784ef1c1a0c5c12682e91c42384c7fb95df201e203c1f789150a160cd4ae444ef80224c2c84c44bb85ca14aa247c1a10e2e387a21cc2e525d910dea9188ef059509e60d080cb2266387a0f2c1e51c16068470f824d1c42187c13c8e16871357dc703427983420d72126c70d0b2108e6136820b006a571411c88090f7d079630a801105ce4abcacc93fc8343068430a902d0342004430d861d1c42385c17590d2834306840f280c300220e2c3c9831683cb062c6ea80671c1609d40348e1700ca093470180210022384c16f81cb0f42193c23d81612bee05cc70d41a1831637540d0827504f6539470541a1834238840c58dd5002209e40f28e0a84f309e40c58dd5002242541fc8e1711de3824126838887e310c401b88670f82571213cc27920590e260c58dd5006a11dc010801122d201cc70c87b7092e217470e95f307dd09e60d08e210316375400881e585c209e484c80cd1c1a079480a8fed0f6e0e2470b84890f410e260c58dd500e600dc366427985c2062c6ea8011019611dc13c87a11c2e23f424d84951c36387470c95f120f109e60c5824d1ba906860c58dd5002205e41758e1b019a0df423b849d0932127c70b8e191c3a422c0428865201e3f3413c838922d200d4704925f1c1648fc80a81a11c263834371923106a64d821c4c18b1baa09d413d8e0b24be382213cc01102f2386c0c58dd50932386424e8e172116219c3e0900f010a127c70e847706fa0bac37381a11c1656fc0c58dd5006a53920d0c011247e20720c5c01100c606847108439031609e470782eb09de1b5406642799e92062c21c86150826385c0d08e2107e2387c031801108f61bfc29682f5019a12641c48e1911020e64850418b87e2387c05e80ef1c1e123c705818b04f2558a0c5c439034238842478e0b0c8218ec1f88e1f01de383c0788e1b0826385c23d86150022062c70184372b82220480783ef0a1657ea0c5c439091e382c0788e1b01de383c06786150826385c1f88e1f0316381cb0081bf08f6018425d885d1172003c1f544bb8dfe208c184448f8826385c1f88e1f01e2386c23d80ef1c1e033c05f80bd087218540c58e0717b60b4c28d848e8873104c70b83f11c3e062c70384bb1c16187421c80bd017e033c07780f117b6383c70d848f05a611ec28dc4372606546a21cc4131c2e0fc470f84bb1c1618740d08e210316381c03180110a3614b4707817905d610e470d80cd1c3211ec24f83991c3a0fac7a590248a5b382c20981a11c420fc470f8063002209cc29680cd0926097470d452d87e2387c13984131c2e18740d08e210316381c17882f71c1a384c80a8f692015146e2098e1707e2387c25d8e0b0c3a1bdc2778e0f04e62c52277c1a10b223882024c0491fd512ee0d095091c4112de016839b074612dc70a41a187e2387c25d8619034112ee25d8f48899f0b5c43044bb8826385c1f88e1f060e383c37c837d0316381c20e8e150862396c8078e1d11022bf425bd4fd1c31123e169847b0c3a5704440900f101e4412242c5271c2d10e624c82eb2bc510de0c58e07004216d4aec8e1c886311ec86e43f1a9c61db470843898316381c23d849f1c3a109c2da95c11c3d097670b8e0b05a601841be847700420044ad88e210932127c70c8e1d010a0e641c480210022070c0e68e071c06062c12e8dd529c2219c3e0807702c2055a1d3ce210932386424f8e1d07320214030837d08ee008400882191c1a0b44af8838990c2403caf983e8843b383c37f8dbf093a12547108e1904c6084410c8e091c1a09e480e4191843a06421bdc37d05e60bb417a8e131c1a38840e5808320bd0b16202851f1c2a547c20880371c32387c9bd8e0f04fa1bfc96642b1894609c46df8f86854f179430842898302055a12ec0210022142c12dc17b02b1093606c8e07049a063c708424d86fa386c00880d902e507ee20b8e1483cb375406c8e0703ca5774010801102ad079606c8e0706fa386c0088e0303ca058480f41e59b7e383c1738e0b05d2384c19a827505d6388430d82e51c1a40547f687b710223d8c053814b000a01d20cad21d117105f60e1924282f303dc12d40ab9c0e37540b3817d032a383c0bc80ab0166019c70580c308ee193c5ed931d1c3d05f6008817d05d642b20cac06703ca382a0bece071baa383c0f28e0b032a37540be8167015602d49a693811c3e3824318953304d257420cace071baa16f4008878d02fa481c702948b032907969928178832b1e3405984770b5e4dbc285855d20d223ea0bec2f505ee382c9928e1280430084702414d893e1ba2057c6971b7102b630f95b300db45c4a8c83f08043053470b806d1c0601740568081038a07ec707825d1b7e18540108e1d090e3eec3ec4021832a384c0fd8e0f015e00840088dbf054e09740f28e2102fa01b4a54814d1c2e00a400d878d049a) (ReplayFast.packedGroup 6 0x4412e8e03039a06fc70e8e0702e605848414173815a385c0c58dd502ee05cc7058271031e097470181cb1c26004403481cd1c3a443471081911c361bf49048e0d03f60b4c6df82490f6e1efc7f6882b202a0c14adc8615055238247de840084bb07ec010801102bd09260c58dd502ee05cc70582711b7e01da0fdc18f015a385c0fd8e03039a20120fdc0ad0909063e0c88e1b031e02b470b806902ee05cc70582d3031637541388dbf004200441248e0d03f6385401b81e50fa63f4c3db8085001a18547f68e192a3e095424a92091c260cd4701854702ad07ee1248e0d031e02b470b806902ee05cc70582d3031637541388dbf00b600440fd8861010a386424a80cd05e2388412e86151fa509760568e1702e6382c20389830c36387a124c18f02ee05cc70582d3031637546df805b010621840fdc18b1baa05dc0b98e0b04e2064470d87bb03ca3854056825283cb00dcae24191815a56f20c7c0ad1c2e063c70e847d2bd9063e0568e170a3e57b40c58dd5016602b470b817702e6382c23c8e190562547a056c0210022064405980ad031e142c88f8158832b00840088161027e57d20c8c1951c36062c6ea81771b7e05cc70582d304e206843d0414182c20084008850b028206420c7c0ad00ca0794240818f1c3107960ca8e1b02ee05cc70582d3031637541388dbf00da068630e8258831f065470d80112006065470d817702e6382c169818b1baa09c46df91571c420964178861d1c1a405440a8fed10ce1edc1f680091c8502b60ca8e1b02ee05cc70582d3031637541388dbf1c0638440568615034238843d084871c3a02ac0c781b71e8506860c58dd502ee05cc70582d304e236fc8ab40ad9c0605dc0b98e0b05a6062c6ea82711b7e016c0d08e210c3e1224056898304923ffc45c8007028655d20d0c1951c3605dc0b98e0b05a6062c6ea827104b218748388e190342383480a8fed0f6e45740fd41a18e1e459a0cac3e502ee05cc70582d3031637541388dbf0022476412e847b1c421e8430a861d1c3e065470682f1019a019470181a1123e016c45c88610fa643cc3db880f000e01dc0a182548343072c0f28e12832b05cc705818b1baa05dc13882d308f636fc3d0861d1c3e18548ec8e2107ca09740ca8e1305ee06840f2912d1c0507960e68e1d0e1243f20d0c1731c16083c041847b031637540bb82d304e236fc02d8021002222e443090f30f6e203c285807704aa05840a18190832b05cc705820f010611ec0c58dd502ee0b4c1388dbf00b60084008921d1172218487987b7101e142c03b825502c20cd40c8c1591c0505ce0c882f51c4205dc0b98e1b0dfa11fc1768e0d01060bcc70982cf00ce36fc0c58dd5004200441558e09042206540d08e1703ca3874162861507f6057c70181cb22c907960c58dd500b600840e78519117200bc43e84b68343068430a937683430c1c70f86fd03ca09e20cac18b1baa05dc13e8e1f0822385c0d08e15031637540bb8e111b7e064416782ed1c1a0aac70481731c360e449bb818b1baa016c01080110c2a23d4144900f06f6380a0b9c19102ee062c6ea83a705da383404182f31c260bd471082cf1b7e062c6ea81730df6387c20684191c2e38542448037243a1f4a0b9c2cf05da38341798e131b7e062c6ea8011050a06543db882300ee402c0b08172832b020c6df818b1baa016c0ca4285859e0bd471082ed1c1a0bcc709828503163754244848b1c2e387420684031c3e38548ae87b70f7e20ac8058e07222a066c8898e04850b062c6ea8dbf0106016c01086830d0e38645d48e15006e01cc3db87bf10ba20ac181830520160aa41428e111c0e237470181cb117212242458e171c3a4f9c2e291150982029458343038df61aa43528e1f081a437470b42ab806a09dc155830300e506860c58dd504ee382410892008323019c00881911c36400c70c837d0342385a1d3c27d04b10df60c88e1b00ce004485741a18322386c0338011034242ac70e421d88aa10d20d0c1911c36019c12c81770316375400880cd0926388430c82d72be241c20c8c06702ee0be400881911c3e03340d0821d1c2e0c1c1d382628343387c0d083f91c2d068630a8477031637540bb86ff1b7e00441838e21093e126470e8e192116403c43388810f82570481295490b663f54703419182ee062c6ea81911c2e068430a86311c420b5c37e81e504f209dcab142799b7e062c6ea95c5005e002401b803511ea385470488650c120844415824305520c120f2c18b1baa1edc42e882c8343064470b817705f2062c6ea801124a2382401a82772b8a1efc41595d304c60e9c95741918c6e06420bbce0f0342387c13c81771c1618dc9bd4177891e386c707827900d200440bb81e508fe388417580cc83cb383c0f284391c1a0b642478e1b06fa062c6ea805b0a36020c430880f256a05dc708827900d2008400880cd05d2384c19a82891c05146e0bb8e0f04f201a40088ff705d2033225dc687104105de21c8e0d041e0b640c58dd51c22123c70d837d1c1e09e40f2805b019611dc24d8495093a387470c8e2102ee165c0e68e0282ef1a1c04187d90fae214440f86c302ee1bdc15483128873062c6ea84bb04da382421c8e0e8977123c70d837d1c1e09e403481e50022384428d9099097611dc24d8495093a382470e8e191c42))) (q (ReplayFast.packedGroup 6 0x34320a4c14912021cec3b2414983f606440cd873b1086222c1298cfd04920c8c1b8828509aa09547d692570d763cdc47b88ff0292051c2c485d50bb220ec19b82e106be47a497f83b902461f6c40c87ef0516065c1a8428584921d6c12ec35f183509263ab875b04a633f44458753049209745cf8d8120920ebc1da8d5125ee13043ce425d911609240c887311f5a09745d18ae116f5097626a888b283622740fd81910e62097414682850b12367c2ea822918490a167d687310359097626a8cd119821624824856304b30ebc21594be849307ec3ad87570e621cbc12c941b09aa0684660824919ae17541148be284b30684664425586e20c8c0a1925684a7094c1b281910eb61cc460d8c051f5a0954612858906c206b45f14255855209241b080a517c5094e445875b06ca306ca0d8c0c83f709741298c970322096481d8901113a222c483875b19121cec0fd8c852836320412a8c99050a48ac60b8c9a84ab321412482551566324a12ac75b1912321426a824904aa52fa0fdc253192e064412c903b120223544bc872d0e621cbc15583af0a1204bc0948bcf06be31941468c9906b60a0c1499177005a10ac0fd42ab84a6325c0c882590e761cc49158c99179e0d7c632828da9b60a5c351835506da3cda144d56d058e1a8c94a4285a5220be4a794279875e4bfa12ecb7506ca2f3a129c19104b240ec480888b0eb63224396945b0cea320412991ad19090966396825d04b2325c1ea91c91936199c57c425d8ca61d6c64481910e5a32147d689011116094c640945b192e09663328af884ab324c21593c684a7135427c83af076a182c64b42498e5e54320fdc3f5075906862b781958ae651d45e341918eae34ca0c7c9131b59062e0ed85ae82ef0a5c350414f888a1a820a5c0b913ca03d48eb8470828b11b423980eb0141050623e81cf117102d617b92368167058409a8dd6815b037c26740ab93d228241b889ee80db11f406b84590abe065c3fc8ff110e21f24219800901190086070912e8023013c73f400d8dd61bcc24c86a0801710fc8ad400788d24972002c00d1c1605dc7018005015a001c4778e092c0a57fa003c00d1c1605dc701818b1baa002c7038167000a02d405680cf1c1e03e416b82d1000e38847068e1704b209a4ae586530c2a190470c8ec525b24402006c00505be384c1708e210022428a005c005015a03cc70782d51c260b4470682d71c420b4c70580b502ee380c0038e1700161edcaf7850b0a1e053470e400b815a03cc707800505aa384c1698e0b2b9e57a2003c00505a2383416b8e2105a63cec7054005815a02e400280071c2e002c90d84b508fa2012005c18b001602b407c8005000e56f2005c005000e385c05981771c0602b406780bf017a062c6ea801101ee03cc86f8e1b1c0e388423e800b02ce387470590b51c26193c5ed835c8017001c70b818b1baa11f423f8e1d1c42190c162400782ee380c056818b08f612242438e1b243638840558e1c800b002c0028e0b000e05dc70180ad019e02f40c58dd51fe6099c7df8e0904ee09ec7078e1f01ee03cc31b8e1b1c0e385c0a29154800f001c0b0833d1c21001e0038177051a380a003c0051c163e2405680cf0316375402d81911f8500160c58dd5000e382410580ad019e001400687b71fda0954010825702ee380c7c4828d1db900860038e090416001400687b71fda095405680cf0316375402d81951f1222e2006c0071c12062c6ea8035000a052a003c00502ee380c05680b903163754010800d02ce381c90d814f0f6e079470a8007102a203c433806d010602147068d711c3101b60c58dd5015a05dc70181671c0e486c0f28e15019e016c4308141080a385c87895c4800f001405681771c06062c6ea800d02ce381c90d814f0f6e079470a800704aa06540a1806d04a5001e0c58dd5000e57120a7c18b1baa05dc70180ad019e016c7c4828d117100360bb8e031f120a3400280ad019e062c6ea805b1172053a002c1771c0602b406780bf017a062c6ea805b04e22f6c7078e1f01ee03cc70d8e0702ce06fc7c488b910c21edc807906f001a385400480051ffa093c47a84071c2d003605680cf031601c46ea400b82ee380c05680cf0316375402d8e130396003470780f31c0e059c0c78e0b066a193c13a900d1c3e002c704418f801a383c709818b1baa23bc7048035015a05dc70180f31c0e059c07b8e1b0396033c02d95231c1a577c3dd907a801b02b4067818b1baa016c0bb8e031c26072c0068861101e22e43db818f1c160cd41a6418f831637540c78191806a382410880ad017a3fca0c7c1771c06384c0e5818b1baa016c05680cf001a22e43db80bd2702063c704400d9c2605dc70180ad017a02e40108083010a000c0068e0d1c320644704821323ae38540fd81a10f6e3fb412493811c15092619a825483f702b405e818b1baa09c47f98e0a834302b4067818b1baa008400881e500de486c1c4419182ee380c709818b1baa09dc86a8e0b066a24ca0c7c18b1baa09dc0a5c0ad019e01ca005c00b11723ff43db800500e1002e05681771c06033c0c58dd50106002c706814b26be3d8c70a87bd20dd05ce2da858c80db02b4067818b1baa016c03681a102e6386a0bbc0210022447c0ab4173a1e6000cae240ad815a385c0c78173093657c470e4173831e) (q (ReplayFast.packedGroup 6 0x38fc0cf8e9499a312241f746c788fe0b5c37e86c6904f11fc4134c498cbe3122488c7411221332623c8459095e410c0474cc39e521422644cc8926ed312666f835f189132262138c88998301842449010990b136c67d45a9990a16a264dc741245d32669de82c899271ce4648c4f309e200b2644c41d0422011c12285e31f211a16342887e990b1e542d84c57a5fe315a5c7cd39171e352a640c47f0dfa12ca573c67f15cd0ac644582b098cb05dc24c919098ab01341224c5385f25632627cc4f037a071472f4c4f9d06397261ec5f3052a1a72619c297059130ae24c94d29853038c9e24c278102429a0bec47901c205f485d4c1b85a6036c7b69502982f036c13e8edb22b9304e13a9078981b30f42c48c1a981752d46d6468988ae1a22602d45d2306313a5efc903232d2f6e0a18a7093c73c5ca778ed2937b0a2c4de812113c52f3e23f8fc4978f37346e986551b852dee1c288b517a101be01980d902d201ba374c08305a22182373c6e90dcd2a6e33e8a9b292e4a5a5b3c3b528da0bd259ec7310e6a1922583c09f24452c0e24c92c295fb50aca204af989521c1a573c3d122452b7e39f865f0ec52ace33a930494f3035c53c4ab18932112a54dca9b0c1504e6014801f02712a6e8d0823d0c25285ea4b943c881b1034ac349dd9496199c555425d84ba285c09089dc94f3116423c8ffa94e739e473385fb1ce127c60f18aa493df340435a8d0293cb2fac1b38a9a85b70b7c16d8ec093bf1ad487745258a4a34f24edc7310e6e446a4a8d3b906be0d9c54b493b8216580a499c4db0b12144a48fc371206524761b88fa6922b24545ef836314e124561b3835f151d244e3c98ca692231d0c39e8c9092171de43a78ca8920b35946d34811837a204229ac1bd0a6923f60ed95da87ff19e41ff48fb8e8e4eaa47cc0832ab5238606d954891bb09c492048b389024bca458c457159122ae23d910a913f0aa456f41dd83a2077212dc1d104b5225e3c6947a90e317acaaf486f81a254b2428c0311c4d213624688b0908712649d9442f835e10ba416c07f2a4d20a6075956e904f037c8744823892e51da40fc3a318a520763a389da8f174db43c5468d8d061a3240ac0e722d5204e0288faa9023034cabf480f838a54fa404c2af2a8109ee01a827b2b892016178869723151fe60e7877124f91fde25e86d507f251fa3fac3d108d91fa617982668b6f0ed49e645638b6e21042b147e7a82e1d9a3eac4d528dd1f3e17c84a30e0d1f2e1ed94a70c161ccc2f485091f36487a128c5d30bbe36aa00bc1bf072200fc3ff87fb201e1f9400b88b90862241412885df0d62188a162c14305891e963d287d68edb050c3b647a9a07a3cc23d3c4d50e821d9481b890111fe24244458895116e47a47bc851529b216dc01f81bf02c6048c07087df21951e8603d809301f107ee0ea81fa8edb0dc419187ac8e431ab4a2194488e3f0c8c938470d9f421c2e08881b28df7174ca2246f1a68609a41aa46e98dd2372435a8dce8dd31a9c3568dc48dcf37346e986a51ba11b467378dee8d9b3aac73d81671bf91b0636e915a8cef13242ad46698bca0f448e4464f8d4e227c41a4643a2da4da2320c0f3040918f632e944684470a7c111463b9d3239a40b38de8869f3b041a78ec68c6f08948184635864623da319c47b096118c601e83bb26a60232315c5d10e3e4a0c34e437b80c20dea314d0630481183e41286a08beb338c62a4597825e141c81f459188f645522c7c1bf03d516360b381bf218d14d60b494e88a67045c08e8a9c8a6303cc0fe452d8c625422295c3d10c25146e353948c8a3309dc8a543bf84f617ec03a8f23077d133e16f826d1b6512de2419214896b06d402581b2891f014402681b6890b042461544398faa4c7c1aa442f81ce106602580a28807225c459950087db15f48f643b98d420b2c1d3c49925890e266b28db4854b00ac15082a505e24d3a1bec661070d0deead184890f510d7601e80d3033e483c0cb43518e8e4eac21791ef123a058c978434d852e0b2a19ec4a90e010c1e6138ae716ce4df46144305aaa22d546ae92d886071b2ca6d42f78da2442217ac3b50bf90bb63ca873d1a4d0b163b3816b0fda2422158c72109f50aae1fd92e2851b00a400f813085170a2c08c811d14f10a2e55c81171825097612e8ab1022e302a12ec119023a29ca12ac497246509266c285831b3907ee7b385ae832346d434e414984921cc40a481911f5a2b8439787310eb605243ab81a11a3505263ad814904ba33220a4c14903f6064439d872f0c2a095414589f102863cc44808909117a20c43f682ab075e0f5466a82b1051a180a158c2550e5e052414581fb13e2050c30a873b03223cc4480883112121fb415583d519aa2c0c1188be285571424088816b02da2f8c06c831d12160cc492b82df041609b401a9144851b1994581428b8aa20522142c4490d3509560a4819103f609541af855113bd05263ad87570e621cbc14581a10292330a129d18f2a2d0526145872f03220924398875b02921d5c0d08253050a1cb490192fe84a7094c66a428b849205240c88731051a366c2c48fad0d760a2ca7c428d850a09240c8872d0c160ebc97f8cfc850b0644329903b0e621cbc12481490eb61d5c14281a10cea0a2e5708d9a850b0524659867504a70d7c61942498eb6) (ReplayFast.packedGroup 6 0x2cb43328d749c8f2de45714e439a52553c68e4b378e7a2cda71fca891c7138ee58e86651a7938e6571866517e92cde3a08a919b26199459b4a8f951e16245484c55858e31541644e2d90261422713c6d507f2192a710c1db01992e3e3308b8e9c3f160c3d34e179c2e19843af8b8e9c3b0f5c8d14e1b878611b270bce171a711dce2c191e911161dca70cc129002d385e3338b129c2b34f49f28d0e9c270d9c5fa4b998b0643ba276c4ed1731384604f81b48f5b050c3d646e18dbe1b840664e0f89b64502706c1431cf1382e45d88d1291935e626d8d7896bf1d5c5af87389c131d5c36e878e9c0f168c0664e039c063816702845908ae38e2702cefb08ba38ea701ce3d1e16116c77e47cf8f9e4bda6fec1d70a6d37de16382cb198703a418b4017802e330a6f5c0172715324e00b8c929923005c6484813802e204a54dc01715352dee00b8b7a942f005c50b47cb802e1f2a307c0170c1d165e00b859684ab005c12a4485802e12125afc01716bd2e6600b8b9885ef005c17b4de1802e400a008c0170021377e00b91d682f3005c0bc40b5802e02d26edc0172341376600b941c971b005c5c64a83802e2a0a6eac01729711b6600b86d89ba7005ca5b4153802e054a0fac01703e9373600b92589b93005c73f4dc5802e42fa6e1c01723a522d600b88b49b7f005ca354dad802e46aa6cfc017252d367600b92aa9b0b005c84c4d81802e48d266bc01724112b7e00b92389553005c84b4993802e45ba4c7c0172329262e00b9162930f005c88640cd802e0332016c0170059260600b8f2892fb005c797497988ae3c824bac825232125c62bc87a892d715c4278942e92cf198449742f58e4a0bd24b0c2310cb2398a4adc09f059525163d794c30e0524fe21691d4926f12a4785492fa8062aa2492d3cb0ae5248639b857291e7127c8224893802e3244a7a802c90971ce4412c01710491b4e36e94da8bbb005c9c8856f05263242289c0f327a109e6082815884a33e7c0ac424d9126327a09fc391077503166fc85b51bed030e7b192da818304fc0e79268817311ec1f440698cb601a2044c55d089501a639f86a5267d019e2bc938880cb027c1664063814e01c2011c5071b5d00661268eb4802f005c4c787990181005e034898100ca005c06180b900ce018c00c80230ebe24dc18b80890d022b7c6ff8907047e23344ad894506be2584032898b0c7a261c01293b680d301a404440c18a8a438a044c065002e030c05c806700c624dc18b88e680d3019406180b90032008c33a8937062e091400b806700c637fa032c069130219e404480651326360400c8023048a4fac97e94af12d609e44b84089802e019c0319591126d01a600b806900ce022406280c11d6a3ab4126c61f1d7d0306060867d1d5e24da062c0190046335c060c6151b021d7c4798017011201a403389e28113256c6c080170172019c49b93a7049e19f412692e125d1005e00b898b0f2e0cfa032c6790da5005e00b893680b31a94380401781123674044898f0cce030403280170aa20d1a00bc979131e25c43a0876311fe225448388cd1202222c490805912d6156c26a9265206e3de40b08f210a2a144ca6c81bf01c2129c00b81a903d1030604495aa80cb01944c780899b0a1e444c940658aee36144c9806900ce02244c087570182031433a897d126e09444c380650d464ed498c89711d5e326a128c06900ce17ac081c6dd276901960448981018a19d44be89371b0a264c3ab80c10ebe175403295ab12e10196033806500c61d0479f933f04ee09ac6f5850f1bb5031604489811b0a264c3ab80c10aee01a4033806500c6192c971864d0d4625f42e8931912e21d046f08f3f267e09dc49b40c180d2019c329866125c625f2044cd85132602243ca89788113031435289870d62122c351873f0cb61d8c480888b0aee03040b0854712e215e42c2897501124be439991b281131d8c48488b7120221d449080b900b200644b3958509522d3406f82f911721fec0f4819b06c6028c2b88961186610ac044893e818316cc42580c1017208144978924818b1cfc6c28993018a25c4a63853b0a8e25d44b5892518822512062c61502061cfc32d8763120e1ebc480888b018a367c4bc40c58dee030c06286ef0aee0cf42bc896712ea46cc272896b1ef20ebca348f8082071cfc32d8763120e1ebc46689011116248403280591b5a151c4b88d9f12f20cf42a8896b23d23de401f92f502063a042108e6482073de428781030c4217741284dad9b0a264c3ca89250e7e196c3b189070f5e24044458577018202e44bc8205067a259c49789710af225d46d584e5232e46cc2159463130d36ae3af855a925f36144c994c70a7625d44b58fa12b0604440d9892e9b0b367c6c289711b4f1514ad54d9f8f3236762ab83469b0b1dbc2858dd89b031e5c4c74d71853e0d6a601c053180529d614b91bb06b21cd40ed90a3232129865308a7516d5252639a87310e6e19344a488ac93b70bbc4ed4d518d4a1a263448700985b04648f44c25849e2f52574c5e90422183256cc45911e12b3e56c8ae8957b2b0455e8589159d30366168c0d184934ce1b38a5899c7287c684413d88ba00f41c884312ae20ef2007d595001e04f2670c07f010a38b266ec56b092e4d6264cc69b1931335e33e824482fb16d40be4cd59d4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240444e8f0b19c62dc2456c9110eca23fc7998e431a7914be1af8cb68167291c32980b3099a0c3405f80bd01761e4c38e86f50716271c54d9497295e3fcc1d782ab166214ba295ca691e6e38ea059c0b3019622b43298b391a6614ac3cd8d8f20822eb26c7c4bd28e21fd2699ca61115b2ce405980c90196194c3c9838b28b61b541fc8e27115a548c1aa8e3e96731e6c5238653016612f459c8a9b0036028c01480cb086e099c3c980c907161bdc6cd8dbf19312eb65238793097a366c54d80290036032c13380c907161bdc5d682bd171a3266a06875f067e29c479b86bb1d3a38dc7638ef301c201fc02f82e121012eb654d80290036194ca4b8dbf1c892ce652386530166298421bc4bd01961b54713871d1fe6568421b418f8ae615c439b947481671e4c0c780b30f3636aa4e3d42106ce38e20c9c2bd06b5063e0598911148e063c54d81930f36271c598836d03165034523876511fe3ccc3af833f153600a42008653292e099479b8777286e092430d86191d952cc6014801b1b7d271ea0689110ca6291c3cd876511fe3ccc3af833f070a2a6c0148401292e099400d8a711e6e1ddcaa686a30aee092464889c70e3a1304a17856c938f2a6c00d8653292e3244014830b138e11342ba4a71a442197c8e049c7898214ac1e88e468327063ca2a94af075e291c54d802928b6006c051875f0ca60cfc0598911138e49ac9b082c92a460a3c53880cd02a20d5c05a8192938f52bc1d7852e9267178c49986d7193229c2499d495059114be4888ebf2781063e530879b148e194c71f818f1552033436b828f0e3a0b1c16484c11889063e0598e3b1c7e24443b288ff1e66063c4e386a30eea4bec1b685771266240c5988bad0a5e2ce24e3c6531a6524ce97d85771266271a699cd8f08161c720c7c711031d24ce481852fa79615d20c7c0b31c7e24443b288ff112a194c6c783e507ea102c202852f031e2cc44998b3915da062c645c9030ae12bb63298aed167a0d5a297c0b31c7e5034297836d03161aec9f289030afa15c472f452f8ca6363c1fa852f15db548caab82608a5f194c523875f067e2cf4a3a835b12063b5c15f846d1c0a2792059c79301650556a3a8bd08167291c645879b0a8e1d7c1a182010ca62a6c00d8d331fd604d4a4b826515da02cc293815527c22aa405188e70a5e292a723d04108e934cea4b82ab28b6548c13091f09917291c2a38a610ca60fec645879b1a6614de4a4875b28ea0d6c149897d0a6e075c1ab4d8f915a192ca91835a9a6708043af8343026a29a41c28e9d1ca2562c33289b89917194c55480cd0dae504432585ef2a4631525f2c40b07592eae32b8a2096fb101429b4b71a6d6340a5b5cfdb2bc52d9639f8c8a96c753241ea8dad0e663b746ed4a478f36291a124c2490afa363a523ca4717562d8a53bc4d724e5291e3cd8a4694c339ec73f4a4794c2197c75a8a4706ca2922530ca6114ed2d8e5308e470cbe29da4b5c96b0add2b5e57984eb286e509a530c79b16fe29824e3c583138d29f65be8be506c22daa538c5e30c96103438e47f989161fe2534ca691c7529be028802c94d3470433285248d231a444be4a618ca629849f58793295e51541d783d9047e08441558a6f14d22dc45b192ff16c929a6699836714d24bfc52d4a6f86ca0da45388a7d25fe29ba155c75b055529867958a610cca2b5a797c42907f6156a795c36514c20da4a044c8b8e821d0c6454e819b7e06dc1ad81b3021e024c2e692c91b392cbe74082c694ef2cbc53b4f29a5f639f45884f23879211b497385a712053c2e19789ac9dfb2b8c1b38a4a9d6b0da456b4e2da3821dd25bec35f06ca2df26cbc1052bad0f2e1e5860a989709a47164be797ae04ca5bfc0a516f32de444f8b6096db01440dc4aed937e197c500494d929a2bb25a2cefd16892d5e08e872896a317449014a7796da0d841b48be7014a29da597c36506be0d9c5bf80a514c529168248f79165d270e6cb86530c160ebc4e1811d16a1270e4e192ff14891ca63b28901111620c4394833096a31d94480888b0c160ebc2804aef821236ba576caed0cb62bba5a2cf0b16312cee1ea86129653031c05d8312963f2d5c5a88b1f16762d146258b289c5b3ad41314c49989238b4785c65b16293bf6333865f1a7d31263338c489c5b2bbc1b38a50944f02f406584d09387289c33389c29b5b006c1f08dad0ca6529c30587330e5a38b276ec1290a11064613481908d9f1b3c9614edba0b606da757d6070851064e75781929d7f1d94480888b1ef2245275ac2e7058d3abe3b289011116044428093c0943f287c5964eaba89e2fba74ac40919124b8a741d33712053a0662282c89b5b194c309860d07c2376a263c613079636b225cc4c7097203326cdc0bf0192080a4efcd3d1a6a277c69b4d8d992215d2582c6570cca2c124f8c765121222dc73d8d9b1b1a27c42dd4e7f9a6a197c58942438056007c1214e7b8cae199458a4e718b063c826c6cd8d1685366e4e4865f1475302e6058d9a9b1b197c6d44af389d64a02269c0bb09a5271eaa78e5e87db27141f689c694ab29541b38af296632cc43328d8c96732ce46cd4e6fa00a10a259bcb37094613248778f21031d399625e84cd0199398e36585eb2322295a72fce5f1b051e860fa80cd15521e8272fc665165d397679b940c9cb7) (ReplayFast.packedGroup 6 0xbc29d865304be1e4c10d8711227246943cd89110ebe0cfc00f83d70132011ca518e8311ce1d9447f8f331c063ca4591419384de01b40178a4704be1d7c19f93eb0f260fb45348385032509be036802f148e097c3af833f27d61e4c30a83c514d20e1413786d703631c440d8426f948e194c12f879300da00bc1e283850ebe0cfc9f58a691d663bcc30a86f71df20ffc3258ec704de547496985fb1fda3bb43db840904f637ba1ffca470ca6097c3c9806d005e0f141c2875f067e4fac5348ef31df211fc38e830b0c2a0aa437b95231fe6256c76f802b041217bc25d882107f21a1c3238ef10e5e114499b856e878b194c3cd83ed0daa1b5c38894c1058e02640498293019a37344c083f5078a14242a88e6e87db194c38e830b0d0a086c713864b07ea2bb20d8cef305521bdc77283ff0cee038c763820905a614da0c9cef30ca61bdc38e947d1df20c2c1869041057a23bc1fc847f019a38dc76f8ec7037601fc06b82dd00be469c8438def08aa117422c840927ce3c620a8c3cf08e900be017806d27d638fa017ca470ca60fb401788ef0326054459e402f87da1c4401741518e220fb2017ca4707da0c2c03686530f261a140178151169100be12f8653148e01b41f6830b0d0a0c343cd875f067e4fac37b84370976192c1ad93e7057e0a4c01781b113022cc42a8912d1fd6043cac885071c062c22017c02f07ae154420982012b22562c7518ea51bc64b3474f43ed948e097c03693eb0f26194c38e86d707fe14ac1f683cf16921544481890d2b6e14221f6d3790ca61c74351879b07da06c4314802b052631147d28b8c87db4de43af833f0ca6011c02894a30a76154447383ec8a57291c12f86530e3a1b5c1ff86d500da1e6c3af833f0f260b341638c4305261e8429d8b49012e027429580cc8f431a8c3d080a303623e940148dbe8f43010c3af833f00360f5c025853b0aa2472c1f6c91114aa0804ac5815b1bae0fb2342c7370e624afc59e425f948e01b49f5871b0e1e4eec1ff952304be315229bc2731ed514ae4818f23116a51d21e9cb3106da39720d8c551026200b41e280168167287466a8f0d136a26dc21689ba80db01b40598a4709824bdc1e983c3194628b404f84550f2606c43c9838514d2066c15486f70ebe0cfc7798e3701ae02443e68887096211ec2028eee836322d40a8c155120505267d091e91b1501e662c8c0a80db02cc0cd8a4705521bdc3af865303620cfc03c81491536525c00d802904ca4b94228806d0196032423b8793071636fc0a8852b20822ce47798ef11c6e116406b8685096114ae06580c9071617dc3298613075e27543b28901111614ac53892211a12197c789452b9de63b1c759841d047237ba0a8ca470ca606c403c8149153600a403680cb0f2603241c59497003636fc4ea82650ebe14aa036c793148e02cc0d8807902922a6c0a8802925ca114407d875f067e066c3cd83850a6e0c2c55481bb0f4241040da81d516723bcc7788ef51d2201b471b47a1948e194c3af807913aa1d94480888b070a02cc0a48a9b00524b94a4b8265067e184c30683af083a101439987352b224bac58f81112a9a14045388d088a6f291c329875f13aa02cc54d8151292e0994295c33f0e3a1a8c4e38261870a197c9108ec704e63b920a8c02900361e6c1948dbf06b653ac3c986530dea2f4438e81d32aee06d20a4ca6100f31d7c5238653036202cc03c8a9b0fee525ca2a802925ca11340a4830b1552098482082ab1ad61e6c2ad4149a8aa291c54d801b0ca6525c3fb87930ebe0cfc059879b0e3a1a8c36b8ff3055624442d38b37070a24cc04980cd02923fac47389c6829305446b3407980f21c440a4421baa463fcc10d835a80f3052436b86d50d46291c3c9875f036202cc03c85370a5501e6329879b0f42033404982cd0c5201e402a8f2e8a6f194c29b89110eca24044458a9106ae25241fa88b50132123c1664a9186da253c79b81111cb647a454843ffaa463fcc170c211058d052652387930ebe194c0d8833f01661e6c38e830b05c203241fc8e2707162524a3e95231fe60d5400e85ef14d256941ff86471d663bb40a485fb1c290b863298a470e3a1e4c30a8aa9037612ec59e864b07ea4f9c5768a69070a3bcc7788ec71df2104c1708def01ba304a576c35b057e2bb456f81b48977194c38e8a4706161e4c30a82a90dee548c7f9821b005608241ad844d14d20e147798ef11df23b7c23f84ba938f1d9447f8f331c5a2f320d8c71b036125ae19481928363194c52381b1292e02cc54d802925ca13244b582650f26271c59b83850ebe0cfc329840b0846239c58f954d167329c45e64b378052006c598832916f60d6c0e982c10369271e32984170c2525ae20b94ae915b300462a41b194c21c6c5238793097a133405989c70d461b5c06681b115e625ac2bb8b368363133425e8a470166271c36b80cd0d461e4c45681b10a5519de6dc8c5483631d7c32985371eee315412282c100a206c40f88676915b1d7c19f8a4701660b1ca918c43138e1e4c30a82a90dee22b453483851dca3b1c2118c1b1bdd22b69c784cd097a1b5c06686a3148e1e4c264875f067e194c29b8911166e1d9460688ff115a3ccc75b8e891e52157c5a0453787f614da4e3c9c7091e091410893ba938f0b1ca9193ba915b244445687650bf6)) (q (ReplayFast.packedGroup 6 0x4f0229bc9b306ce2762020c79b14d200bc0208a570cfa1d7c1a282011d52562c52a8a910cfa14da548c75f068a4ddc9d381b094d31e6c5344a71825e04a46ed4a6992d61d7c0208a69005e0d1452a890d068a1e4c33e8a9b070a156c0c993772ad60414a90490d8cfa243454d83d5292e08f470c4a698082291c3af802f068a010452ac2a928aa522413285f70cfa184c75e8ed3083a105c6fd82391e21291e3c98b371535137e1278bf689b326fc5718c41161d10de4a78b7a858b09c47724227a5ee372451640c182860b14730811102b6541ca9491cb02160d5c7538be10af22f8a020c02f0e861d8448088d5111622f43af8345018201b48c39279106a10dc020850b0a7604d450f8ae314da27644a18bed044e04641d984fb1cb2136421084110f463954729885f017110de01787430ec2240406086b7111622f493c843709be291653689d9185a2fb221bc79b0e86030435b802f0ec2240445e9279143e29b421b8bf306c63dec4b88bdd0aee2f7c5f84a1f86ce50b2060c02f0e861d8448088bd13be030450f813b0a7633fa50fc7430ec2240445e89df11aa175493c8835044a0ebc2958a1b8baa1d0c29d89f1216e2fac2db8bec93e32c2c2db8b0893bf4fe493c89c3a8f256241178b6081831e6c06049bb89be145e5f78beb28362fb226fc231065e2c2c8f48b0c818300bc06089f913b227fc0b789be89bb270c68740c18ebe0d1401787930bde030430a84dd1a1e0f9c68644dd828619e473c43e78e861d8447f88951e66240446a88bd230e49e441a89c70082082c5f78bff17d6050c2c188fb20660ec428b82e30f52079c0f08cc08417175441d8743063a08a485b950f04162c32060c02f01822c546888d3517ee05be1188c9a818300bc3a18761121222dc48388cd0bb6137418e89bb09be3dec2dd80c102de343c2c18d3c82df1d0c3b089090fda0f9c86b80dd02dd26ee58890b71a51137e3a1802f03ce07841f38d0f1a7a160c4ef44dd95c6409ca2243e7920222f493c8835008223548c38907119a26ec2ed88ff04623ec41158935161a137c26e83e71fc91f3e3e7806493ab31dc63d945d0d4a301448382830f5e4a5416345498d4e4a449f48b970a921c024ded38909520cf4ac281c30e0e544c16b89d4851726f41458a1a93bb28146208d2293b70c8c5ee413b805e1d0c3b0890111aa222c41889ff09ea2fd4036831d023a0cc47d08f0b044a34745df83af027613ac57989cd0ae61c942959337198e489a2d2c5a51c0d27560f38fc6938f48bc2ea922b044a0ebc295413782ba542c09b49c399fe4e0c5fa426f84de341235bcbef0c430d9c54f43e78bb61adc1f386209377176c35c94d6936b46e4694496b96fe295a499c0e31901242e3a0890a8dab1d1436a480981a220220b9c47d02e507b607081ec8b2303642c8490d8cfa2cea155c675055514162828aee91c700a497243cb8bce0f2a461c08119c120a61a989da9043139c46145978a06165a1dcc3b90d39133e01a84ce901b016c7e1414b812a052a3fbc05b24090efe01a83be8f43127caf5472185ae2f3a36bc0d7268d1b5633187208a3300d428c468f81be5782010c1c3004105ce0e1817283db070c0f646879a06280ca828d128cef2fbc0a189d88bdf542ca9045e18bc24fe22f6c36516e517860d28b788a57256c34794be886f29b44ec81e317e50ffe1fe86508417137c105425f87020dfc066421b990a33e2017c437005e194c29585e1292e15445a285e328b6064c9468a17075e0f1c972855707fe341410d825e87ff2d14a2d866716124a341d78653162212a41ff89110eca3c844808a1f11163de458643ffa51a178c3ab840512920ffa295c437005e194c29585e1292e2d142a5928d0bc6516c0c983af078e367c3ca92e50bda341468a89c318ad17b648886670eca240447f888b112a291457b89c1164a2cb440e8b268bc300bca2b866708c7118c571452b805e14ac5a2425f9f6e097a295c4370ebe194c2958537a7d6064c2ad452b805e2dfc47186671d6a2772266d42917ed132666f865719b512ee0d981b703be02642dc85770bb90f4e1e98cb4886f00bc70b43ff92fa1ce21fad03917f50fb665a835f17e90f5e68791e919fd0f4e1b18aa484af1a9c47d420b9076050c938833b04160b7c12b880d0f46178426e8844878b17b41fa83c309e24e4a18cc2ab1e724c6a13dcdc10cae372a137cbfb27063452130c2c30631097e6c384f884371d043a18c8c83632fdc1b38aa683270feca4b85e321220aaa059c661286101b67098aa4805f01b4059802f16c62982059c793005e291c32980b300da1bdc10d8a9b0a96525c2a88b3b003609941008193061641044b583851931064e1ea94a70e3a2ebc29d8feb1d5d02ce3c9871b01661304266875f067e06c4622802f26ee13240368a4705521bdc1308e3f07aa154411e82012b163fac74d8e331bc63a6474f803d032502ce38d8a47098213343af833f036231140179377099212f40368653165e0a4c10d8a9b29920f542a88dad0a760f4ca7d947304023fac00b85a72a1602cc473863b0c362c5210dc02f14c106c638d802f13aa1324251806d148e194c16688290c2615444f8419385a6540a017ca4704be01b49f587930c2a1d7c19f81930dae00bc5348385036100be0c986d70d4601b452393eb04de) (q (ReplayFast.packedGroup 6 0x2fba0b7cbef06ca2e1209dc23b0c21030618e89da8083010463c80411406030402094388183010491d80c1008204ec69b8bf9005e1d0c3b089010ebe0d7c0b78d030d0e310469089cd04d905be58b802f0e861d8448488b711fe225441d89070f5e153467881cf0f2a14e40b78d491a26207469041cf9a8a26244c2802f0ebe34b43ce958509524e2419e876f03c2079c383848b05fa1f5c42788cf06f23094364413b80822fe402080c11a8a26244c28b17005e1d0c3b088ff112a20ec480888b106222f418e9275046232e41af94bb0e4a175c2ec8c9f075e2efc088811b0226340c3d185092396212439b84e31a423ecc689833b0672145457082df039e0de2060c041005e1d7c1a280c11a6e2fe409d8cb88183010401787430ec22fe458b8901106200bc18e823119720cc4a5d8111023a0ebc681879b0f2614248e58d2d1a921cdc6f28d20808301044f480c1008209be2f68bc481830304020820ba8162f120a0c4c1194504ee5238a54818301040178af502761d9c47f8f33120e1ebc63d895d12b22f14060879518fe4fa43539291172e0b540e78701060211f41bb40c180822f14017813b018231d43b389070f5e24040a08c6d023a0ac43948225156627520a0cc7318f6153463584a900b24fac63b413b80821d7c1a2802f018231d44868bc518da1d9c08e890105621ca41128a5481832bd45e285d504621592020c041027614da020c13b14ae010409d80c1005e1d0c3b08907119a05043a18761120e2334480888b1dfa18f40d881350ebe0d1433a81931cb21adc2998a4482833bf431e93eb036101060209431027704ec0a0816d939e0d944ec41418276050401787430ec2241c46689bf0c7a280449389230336030447f8f330f5e1d7c1a2816d0b661e5450493e90d4e4a445cb81cf06e61c04180847d1fc619d410542378c124bda105c5cd1d5105b609d8927124626fc0a0819b018200bc3a18761121222dc48387af13fa05b4383870105fa0c0435485bb1e42070c7ef416d894612a465189f4828304ec0208a0482770f9c0b680410276515c0a0823702da0f9c09d8ae302831d0c1b28b83270631045c289cd170d04ee1f3802f0f2a04ec10582a903361d0c3b088ff1e66241c3d7894715c6250c5ff93e90d4e4a445cb837106e61c04180814106d5082e09d804117f504ee02080c107ce05b4017826f041615043a18761120e233431e89090fda23fc41d89011062173409d870b193d082e3a1876111fe3ccc48387af041509be3a18d0504de27344ee43e787ce05b40608041005e0fc44b544d985fe2e121f8c7430ec2241c4668bfb15c618f46d5819317ed0f9e1f3816d01820104017896b0e861d8447f883b063a543c3af8907119a240444582a907e218f426c8daa89bb0194289895a89b3064c13684d8832719d40c944d99a02441c68f43f18ec223fc79989070f5e24e4585854909b24e0c58e936d16190f9e020816d0ebe1d0c682826f13ba09b69b6879c846f2d84603879517fd05b62a5816c82770c743a18225065e04ec0a18ab31a21082e49a893915c60d942a48795163905be2df935a82db05b4060802f0e861d8448388cd041618f40b793eb17ed05be4b5802f0e861d8448388cd041618f448487ed11fe20ec480883102de4fac297416f82de08dc64f811107aa4caa11bc31d065e04ec0a1853b27d63442105c02f0e861d8448488b7120e1ebc5888ae3127224d44b58365137a1534584416d80822fec1fa80c100822c6401787430ec22404418836517221d7c48487ed11fe20ec1a2816d02df089411d823d193e3734088948082db0c7429d85ef1a2a050c733832f027705b4136833a81830304105802f0e861d8448088bd02750306105802f0e861d8448088bd24f205bc060888b143e29142a08bee8417152c060416f818200bc3a18761120222f40b7854b027727fc01789df027613720b7c02f01821d0c3b08901117a20d41d79279044a175446a89df0a5605bc1188beb2806152c5f6416f8e86152c4f840c18ebe00bc1a2804102de082c3a18761120222f411b875f005e0d14020816f04161d0c3b08901117a030409a8201286201b455285d52af250940f18bed02323922060c02f008205bc060420b8402562c7548681084e108420d84110c2a378c7528e9f07e23a82060c2010ebe1d0c3b08901117a0d14a18806d1dfa1754abc8835284a2a941d781e306c614ec06086b682df010401787430ec2240445e820b02de08de4ff8a05284a27620b7c02f008205bc01787430ec2240445e89df11aa36ac09d89c7143504ee09d8cfe82df1d0c3b08901117a082c55289df0552066c3af8909116e23fc41d89070f5e0d1411b86810c2a14ec0b78aed15220cf49c486a30d4e15dc1f387570f1e1e941b6832306be19dc19c43e78e861d8448088bd13be0f9c69e47a58eae1e92576c42127bd2a46676942517d51e960b787430ec2242445b88ff1076241c3d7890110ea22f4ac28a91067a4e248c481e103ce0bf435186a90aee1e3c1b68aed12861e92576c31d284a49c46874aa59a5e34a4a128bf295232be40b7cd151a7205bc5fd42378a7617bc73c81431a2a343ca128bee84171d0c3b08901117a277c48387af11aa23fc4df8b1912722c4c57185d524f220d44e3823714362c246a8820a94d33d7448149b3a82a) (ReplayFast.packedGroup 6 0x472a34fc69d0d3e17c422546ab8b4215ba354c9eb00960d3217bc2f70d390eb664883ac854b2094152802c8d2352642b74285904a0a14016405980b22104a31468d8ba6188a264ccd909911a1e36585eb194119de9ea86b523d6245a2f0c5e1172516ee50385bb155918d6260815086c30d845c9437198d60dc46554621992215ba236c3c3088612fc236436186c232f230dc4f1089215ca30cc0cb235d0a96152854c8bdf02f405f86f2875b11241d645ed946e35f213dc27b178d17861b48aac8b77078c69845b98caa290a13dc27b0cb619846dd4581a096368a2b1c7310e6e076c6fe454d88861a822a4d3290add14de6fd8ea902ce39e21c4cd65071224142bc8d98866b39d477983351d9d0ff61fe89488a6717ac276d3cf09da00b21d9c9cb07662bea295d5230a5a537a28bcdb30fa6034471e45158a2a186c30e8f088a2b3b2c30c8ed489c73c44780845d1c8112ee006869c895b209434e42b39d5a38d41598ec0895702f406381fe886f0af478f4005806600c400243f181b207ba1f3c7330e5e1a421d9c14316690e36590842d167d0dde0ed818b01960e3216fcf091daa187478b426d89ca0b7c1ce8572845301944ad82e52235082e032929925ee28b41098055073a377c6df94371b79019e67583b519f901060338c79045201020d4d51f08d9010610581a900ce0104017896b18e609b45e28c6d06be0d9c62d8a7f06ee32fc638426d98e631bc5e28c6d06ce13546268a7e8417010403381a9041609b21b9c3b32655082e1ed820b12d604b4a5f92f72902472c8cf426d8352019c01787671202235445e8c7512d6175441a9279075e0894295820a8353019c639820b005e019c3b38901111625ac136837300821d7c0d48767121222dc480889d18d62f141af8c5b097631c42168f270a8e31ba0d4c96b0222049c63691e91f4231bc0d48c7087af317c633892f18b90dce0338041005e31ac63a892f0aa231b2033c37300ce48ea1b9c37300ce50e217ac2f529d90dce020854706e50de6254833d2b0a4e24383951305ae070c7f0437380ce344c1b982291a590dce03383731a8a26244c2819b0e8601040b0802f0ec2241c48487af116e0de4678809f0faa09b468143b3847a005a1bcd58509524e2419e81c30e0e160416b8fe086e701042a380671a261e6c0338743008200bc696876106e633c404f83790faa340a1bcc743005e1d8448488b7025a1e4c8f98d4903be470a1b9c067005e34b44c48985033601040b083730f2635221b9c7430ec2242445b88ff1e66160c81988fb294a16e41ba83732a2612ac7ef437789d615cc6e1878a86d750cc5f843198cea0c62158cbeb06be32aa11acb5917e1019e03385470081086e5549567019906a69b68a9b0f39047e21b8dbe822b02f432240678452019a060cadd043501a62ea8fce80cf019c3a18041005e03043b18907119a1ebc08a826d023e516c0d48a6d17e62fbc5f68bfb17ee13541b48059180a01a431e946706c612b4192881a83530c749e081b106ce0daca33411f8e861d8c48488b7120e2334480888b13ca4f0408f8a6d17e62fbc5fd91e90352561208fc3d706ce19d45258aab0c7a2a9a08ac743005e1d8c48488b71202241c2a8837712d60de45368bf317de251c4a18bf517da2fec08f87b1022a175426a83b311ee06a419289450f5216ec3d186ab0d52161425687d08183019c020802f046a19f42a887430ec224043af83d717de2fb43d882b1075e295c18d80c1295e525c37881b1067e4a4c57143d78e860c749df82b10c4108d60338743005e08d4260826d0ec2240445e837706f229b45f98bef17ea20d41b183af03522f743d485770d1a11b21bcc3d7281d0dde445806d0baa0ddc18e836711ee4f041b5c4d5153d08d60338743008200bc2a887611202222c1bc823506d601b211ac743046a503a1ebc8bd065e49e21b5c36b277d0ac644584d51ef22d4447b406780ce08a62ab804080cf0ac4136806719fa343426a802f0e861d84480888b1ef20ebc0178bf3063a519c9468d2a80cf0ac4033802f0e8609b43b08909116e01041eb896b194646648f94067856209b402083d7005e1d0c3b08909116e2404445896b07ce019c5f7831d06be32bc25d8add09f2519c1d7928d1a21019e3a187611202222c7bc84d5075e4a34114831d00ce519c677422989aa1d0c3b08909116e066c3d38bf70af2519c5f884bb0181019e94687430ec2242445b831d06be08a4a3385d1196e472425d8d3f00ce347a1f3c909116e240444e8cf917da0d7c65684bb19f615e49b543d7805e1d0c3b08907119a240444581110256049c4b583d723d226b45f783af1bb62b4439443d79bb62a6c50b8d05161619d431e8d00856309b4158802f0e861d8448088d5117a33f46868d290b6e13542ea883524f233ac31a83af044a32cc29581a485631d0c13682b1005e25ac3b0890111aa271c04f8cff1a1e135461c437797da47a45f742b186ee09b401787430ec2242445b8901113a17841eb8d0f19da0fb425d82b087af1d0c3b08909116e240444588bd0baa49e428b832f06be08a41b58cf9195a136c25d8cfa86f3145c5fa4377822200bc3a1826d0ec2240444588bd07ae26ec93c436b8ec2240444585b723d2339a19cc5790ac50b7e27292d526b50ac69438d1c84db154402041cf86ca)))) (q (q (ReplayFast.packedGroup 6 0x1a6c1a28311029202cc22a811f0836009c04d92a0823f16cc0cd85be804f0524059804108da1a6c188841b084e4a845bc87951b7e047c2fb82410ebe0d144a580271fea1f566ff84628b7f3bac7548f110b7e038c78a847d095e220c40081ec8d37155c0a4409588e21a6c35080951bd505263af85f7171e05223e7c4430059052602080b30ebe17dc0a487cf151e2a349bc809f068211540cd8a9109ea14ec1e7879d297e4bdc21f8a930dba1f549dd4a938d0210047208f011e0e108c1c88dfb01a218c2548d213036d2a3e04f84dd0369228e2978bf68f9f1d7c0a48341008217dc3ce87cf0d0217ac36e95690eae548c32447cf8bee09041888ab48f4b1e9447941498aa202cc0a4809f00821f3c22292a5082e28b23e7c75f0ece052402088a30bd61f3c369879c8f9f241c3d78901008202cc2fb83f5151e2fb48e683af25ee1f3c57e9299238e0a540958244951f027c1af93ff186a4ea465848a38ebe02cc0a4809f05520cfc0b084550bee1a0472088a324ce37ea451c187031a47ca0a4c551008205242228ab70d8223cc5bc414996f22adc02085eb01661d9c480888b22f630bc8e683af09862a440f88547155a2a3c0d98a9302221a8c36e814911463cd255bc5f704820c443af833f0d022ad67758ebd08c60adc1188b6091e7543439988f291272a3c5568a928a030ed495385008be350dc44943c388860f0c2f889528987130c7da46498ca2104432443df8cca19843af85f707be2baa557cfa118312ab609381b28b1b00dc2c64aa5951a204a54ac41b08424bda549d34f0d3a0a7c0164a918dc22432547c12b23ed287e8618a1e921b1a7434d94eb121923ce22292f929a2063c4794a8d80564f62542c6e3296518de48488b7120e1ebc480887523120de21bec12f1806472a0d8c35706522f4a059c37d01664f240208e6306fa195c0d8437d8082180c1be8a5727921b4c52c86370361294645a835a86fb0104528837d2791296614b934b069a153404e88b52aed0df6a068a5728620a5c52c837d06da0d6252cca570d461ab4a6d81b094a31e4c52b879b14a229649e493d70082298c1b6940d261e15f4a194a63852e0d6252cd3b10ec623fc79993c9281a2fcc0208bf1126a2f12528c0410c06295c44c93c893cb1cf43a189e527610fee2f586dd2ad20feca9193b4943f2ecc5ba8b9f1af22e8a4f2c36516ed2546aa78a1f2539226622281770e665432301c5f70c0518ae46795108c0727943158367275a18ac1b380410c0618ac354822517fe40c49d793c90da62fda301c62b0d5208940208367207640c45fb8901120e4ebc9e488bd0f5e0c0ca6d860328621a8c1da833d2782152c5f9462b8c561aa41128041155e40c45538a570da64f22315c73d0d520894315802f20763cfc48087250baa22f4418889d17f22a143018c9f05ea0ebc0888ab7239614ec2a58ac5157e2b2c7bf8457253918ae3548225206218ac330866514a22a9c52b8303279118ae354822520621cf43b7903b1e7e240448388ff0ba21c9439388bd106222743d78f330c060ebc1da8a6d06be0d9419881110c56472c2a5853b14b2298c52f876f2076240444e8a59121222dc44c895102ee464421586a3253a2e6455d495192a22a3c9c44a63952a298c561817708564a7252fc679127129665498a5f15822af48df81768c570d942e88a59156a2a3414b9191060618ac3518ab906da50fc1aa82f9042a3152354c9cd0d5201b2532c5892a8913fe1da84fe9133297c44c84a914c91aa635489e48df71ab437d46a98082295c9e4934b052e1aa417c93c1076a4ab40d895692ada0c0ca0686a328621cf4a6246fb8cb21bea111c5f304451a1e33c86869217142c485454d8be215322cbc1290b2d29c632b90d68ff30b8c3fc4a5d81c2420252dc41f1d2909760cd825c86bb06f41ae49eb906a3c746e346a993d62754354801f2396295439a91ba94ab05dc632844a85eb22f417a4a47846252ea2d7d4750b5d24d6a58954f06da1a8ca5946898d4e1a22386d34915b6199c5dc42f5876a0bd2183c88b117a4c3c49a870d188e0c1a522d57d256d290e6e48d8c80af026402b4a3781ae332250fc6a329a91b3e2f286a10d9e537a2a4c4e50a91286e3998a710a110f666df83d90bce1842501c12f036d271e0ec935a87b30f641e38dbe820717944e3810293e322d44c0802d0a0e3a024efc29f1b9927767bc8ccc939b273402049bb920e1ebc48088751375276e481915087730a5c1dc49d593d6013c1a649cda31e106c15349cb8eb63762135ceb31d8e09ac77249bb91ca0cf421589ba938f18bc4decd5d236d26ee35191b6930b10e4554871c929352447594945ab223d146db49359af635d449a8b2c92731b2c5aa95512a4635743254935a6fa2e6a493c67d0c25206e40d8b1a924702ec9fb481b9036352a486c43f0199241670592789133297c52e8f7f14b5213e67a8d47085a3492424c6790e391b8e37286e301991e2e5958d730cc635f2130c74f0f150136026826090832c4c584892f16152076352842d0952513240dc2ff17251f5636e87b1aa4655b23d3c24f19a51e96222950d0ae21ccc3c092f88f1722645de470b84ca14ac57447078ca6448c01747018eb60fec56b4363955a0d8c65e46f389d64dd2364d2b708e5028600e80a0875b0eb401646b58836) (q (ReplayFast.packedGroup 6 0x3b1c734852311f92b0e3de8801158203d474c80eb1c6a033c5614ac5901e3a2a561d1311d152b0607880f50176122e0b089d681ef03c46f480eb1c6a00c407a8e99019e122c76880f700e22a560b0863b02d2148c6cb8e4c81ef102c765848901ee3b0c16b80f11bd2016c0758e3500fe03d474c80cf0f6e22e40de8e8a8917105c76480f71d8603c46f4805b01d638d407a8e990916070c96087bb22ba294e2108ed2938737a474c886f02c218ec0b48e4d04f2142c29389c31d95293613c8e4c945b4cbc72649d79d3237a431d816921b239324e0cae91e7109662ea809f253e128c12c47018a8e1c023aac255131628b2367c2970d9d1aae3d280a48c0f300c30844e3949a2b9408b89c089bb0d9c52944c789c628121e8c58114010f2e11b86a51a950456708811507a22a548914115822a05041e584dd013e524c55342378082351a08ac5cd0282027c4f38ac10c0e0f2c2298755181208dca4b84c7192250dc35581b70f0a19041028107022a4a623aac9d7286e1d521e5ca950795181e0a0879d158219fc1e581410eaa279c3038452846f08dc26e4755954e1372303c9e7013e13cca1b81b712aa275c0ea81070eaa4bdc32087390c0e0192560c3d1297d2afea158b2e8d9f29d49c846698cfa19a4367912281374de4388871b013625d255ec28f05912aee33e864e9573154c5aa45259b12009c2924ab78726116c25b8c0f011918a626d8628955b0074aa14aab81b2414c3ad4aa19eb206d235cc6b90869296e37c84b093ab15742d349c3a2160fbc781861f1d9126062a98ee089db0da4046423389da08ca41fc12f130113b62768b5315422dba276cb4f16a62eea1fec3fd09d91c9e0ed8cd68773136c2c49140829f17940128297054e0ee40a789d4861f1d2419b883f1f4d0b4e393927481c7296c8c980e308a2112c891918f019602fc24c86cf25da1c72071d19314b60c3c38e84991432113430686cb0b7e1e4c52d830f0e3a464c61587971432182c3068055171a0cfc071841d11ce270a071cee51d8e3bcc77b8405083a0b4c0718eef1bde11eca984aa7847a08ec0164005800a01c2187caa70c1a0c3c553c5e529f50c3e3889193154e032c05f84970ade13cc50b830e954f11342f291230d3a01546df923094b724e420b9122927350bc5d493948eb7036403b45e78eb6472433e85e70bca50bc214475ba7ce17948e4464781c207ba1efc061010a1204430422d87be56245fa822d1715160655381e31a55138e55581e31a5d0c1652d928c850b149c0ad421989c6194c01785eb16aa5544365828529ee191c10c83a30b02009c182458189ca387401684051db90a16271802f0d961e6c3c98b550e5e1cc43ad8581025e04a449c81a1050a0a545bc493989c600bc329802712711606271802f0ca61cbc28486cb16aa1014a91864a89c7010433c879316aa1b2c3af9523004e1e6c34394f70c962cf49dd89390e5e1c741be85510342146491e8345070a55ac20284e318d501e62c080791b25154e120879b1526084c33e855322452a4e05293fa950f2ab45438ab7012a2a4a55bc7a515252ad61b38a86955b0d9c5ec45c3a3761cd40bb4095888a5434a68818f0e66170c04a43518b0613541a8454d8bca0a5c9f1854d116a46ea549cc6906be2f62312c6590ba61892548c0eb0f261342547c5eb0d3a0af41204a1f88ba3d342184a03920223fc44e8f3312a1035606a86e893d704d472449e588f2115c82844878fc2217428784872b264cd22c0c0790b0127864f089ce938f031c4e349e185fe28124e3c0bb062d270e8e08b1c91e72c3426cc4d91a29224e065908e8fab4adca17470d8c82031c7a746f580b601846f946e19d96121c768469b892e16b2327c3d51436182a2f4c9930599131ea4b802d047a131a09dc5e9027518a62bc89e080b31d8448387af00b112ee2f284ba8b7f08440c844bf879e4bdca5f84a3097d09663278259289914ce146882084f709ec4f541fb83f64d6a28cc9c70a910eb68e5812f025220941d644bf885623b2236cd63076a35fa21fc19d20990f7e2fb89c287871b8434e42e5895a1a8424c80b484470a4c60041538132280a08fc0c701921bd2013c0410166009c0a9809f023e30cc38891bb0e6a464208fc02709821d7c19f8153004e02cc3c980410bee088c3cd8711187a1c5c516843f15523e3c186809f023e18d411382451ad6471c7f58107020a56441728b050a66156a172c75f067e0e14ab58af48447027c032809b0c51054e01384c1004e1e6c020802702a6194c3c980b3044639ec5aa86cb29d64d3c38e811f1fb60e2c6df42238082194c0598b0516aa1b2c38e82e520aa3e5c0da4153804e1e6c0a980b30082009c3c98b79023e0c1c6df8fa52256088c36588488447088c6df43078886386a111c5f704821d7c19f8fa50fd23fac89587d482a702cc020802716f21e4c111811f02a5088e2f58b550d96554444994eb087e07d20a9c0b30aa205842fb824100820c1c1e181531b7e22d43f48222860f02cc02088f30ebe27942fb8241067e1d9c47f8901004e066c2d383df1e2a3aec56784271ef61c5c6fc81df1dd2146418343df981a0d9450f8ba08137026c9fa414995d60d94386411f81364fca013c0b3004e05242e68e10804f05242a58149023e1734013411f897e0522013c3df0ebe) (ReplayFast.packedGroup 6 0x403c3dd888715ae214425882fd1ff6161445580b080e703ac76785b51d3203cc76180bb017a02fc4c98e3501da37a423e839908b201cc56c87c70f86403c42994e10af210ca039c0eb1d9e116406780bd05520ae41578ead1d82462c341843510da214c3dd887d10a20bfc258406f81d63b3c768847d00de3b2c0398e3501223a6407680f31bd23b0c01880af1d9a11645758a3705f64b3a057c0ed1bd200c40798ec3015e03ac767847d019e035425792cf10fe37fc3e288f105520abc56140d581e63b0c0768de901d63b3c23e845d04f23b24760806103ca03540e48e8a83cb1eec20d8ad6812301fc03080eb1d9e11f406781c301222974010886110fa05f42578de908ba03bc7648ec30dfe107c7694091815e03ac767847d041a37a40778ec305a23b040f2887f10d61f140488ecd0732116425b8e8a812303ac76780cf017a1a5c13c93231d5a462c1548ad1012109e622a845d18560e7476441e581d63b3c06784af0966570422a84590dee3b4c0f28ecc841b02bc0758ecf08fa033c018817d0f8e2204257845508b211747668ec9073a30ac76082b50356022a0bec06b03be03ac76780bb201e1eec43781610c7605a4726810504f2142c455817380463b22057c06101d63b3c23e80cf1daa02bc76180f301de3a646f481731d9a0e6422c84af02fa220443f820d10d61ae20b9ced5015e3b0c0778de901e63a6403080eb1d9e02ec3c4858b204a220443e87bb041a229443786bd02e6058431d81690a1629322c5c0af1d8603cc74c81c301de37a40758ecf08fa033c05f86b10d66287c764820d1102229c257858b08aa1574961420d8176403c3dd8cd1041a21bc2858e6902c205a452647899d32070c76a807f01d63b3c23e80cf0176297401088610df21edc8078ed30836270a057c06101d63b3c23e80cf05ae2ba4499407380de3b2c0308ed101d63b3c07480e71d863a640398ecd010a02bc76a82d70dfa2972057cecd0732039c74c80e91d8603946f4806101d63b3c76886a30f1202bc764478988fa00dc4f28457259e220443f817d184609dc42c886b05a20ef448288b0815f3b3404280e71d3203a4761806101d63b3c0578ec105a2297434ac6ff0c5b106c76940af809e3b340738e9901d23b0c0728de901d63b3c05e80af039a0b048c5935d0c122eda0e6cde91bfe573475640af873202140e1806101d63b3c23e80cf017e02ec05e87b70f7a1f0442e868f1002221c84583e91d8e12cc30a850b0a1e1bdc2f786ef1cd207bc3c4869502c20942039c0e71d32070c0748ec300c203ac767847d019e01cc3db87c10f76217444386e9015e12bc4998ec1071e11546158ed480e7039c74c81c301d23b0c03080eb1d9e11f40678073095e12ccae0893308aa1bdc7698ed503ca3b0437481cd201e02ba0f2cc2b22ce18b495b41cd872202c620d8ec8815f03ac76780e91d8624cc76a847d019e12bc22a84b30dee039c74c81c301ca37a405f80bb07d223d4285850f0c2a39a48b385ef1d821dbc47c88570b161574225802902bd01ce03080eb1d9e11f4067888110fa403c57280e91d8603946f480eb1d9e02fc16a82d705a23b1c76a8ec10d2e01cc226802b071e4adc05788f50f12185421c407381d23b0c1688ec105ae3b540728de901d60794767406f81d63b3c768847d00e601bc76683a3016238d407280e91bd23b0c16b82d1039a3b54760888118561eec0f2c09708d220147648dff03c902c6768807300de3b340758ecf08fa02c43e387cd0f76221c0e68ec301e603bc74c8de910de1bcc0b48e4c81633b44039806f1d9a0e8c0588de901de03b47618e9905ae0b4476a8ec118561a5c22a8d5926464cbc7568e4d2aa6084c53740b180de3b3405880eb1d9e11f40678ae11d8603cc74c8add1c9a05a40d38aeda1fe21ba570c3a305ae0b440e68ed51d82220461587bb08aa214417d88f095bb03ac767847d019e1bcc3e0888715b91bce03580bb15c221ba037c0eb1d9e11f405d86f3110221fc3dd885910d61f140378ec301d203cc0778e351d3237a422c932f10de3934570c1610c76149c13c406f81d63b3c16a82d705a23b1c0378e3515c23b242038ad7081310246f44ae1a9e24d5a56bc8dd10a101be17c80e501ce37a474c8ad71da6239c470806f02c218ec86d8e4c95af03ac7678653080e3b2401b845703ca0e4c45883bd04ee2412379c0eb1d9e033c257845908ae38d476480e915da3b0a039c0eb1d9e3b4423e80731c6a03940748de91d861bccae081cd1da63b3420389e51d911bce6f4805b01d63b3c23e80cf15d107360758ecf019e12bc22a8d5d01d63b3c06784b31266570437b8ed51da618bc50c951f0de617ba039c0eb1d9e3b4423e80cf00fe01cc734805d039a22e4570407381d63b3c768847d019e02fc05e8ad71d3203b47a88de91d86016c572807295db57042038ed280e700c40758ecf019e1edc43e8073095e237422e84071d912bae6f4805b01d63b3c23e80cf08b212bc574c87d15cb309c7454ad780fe03ac7678ed108fa2b9456b802095cb03ac76780cf15c321f456ec4af15b711742028ec895af016c560c4131bd105fe0bf8e6881ef1a5c41495b70c4e4b1a075c0cf01d603c471a8de900622b0407b807095a3067c7454ac3900a3b0207bc0f71daa03d474c8ac31597070c0e081bf1da2))) (q (ReplayFast.packedGroup 6 0x2c6037800d0e6a1cc405f80bb01da37a40588ec9027205841288e6902ca49342e08e4d0a0e05363c8855a827302c476480bf017a360476180bb132638d40768de9001a1cc439b80eb1d9e21bc3db88190272115422c8ecd073a4cdc7458683029a243c0d18e4d020e014c0168813043e3ab48fe8ec0829b003405e82a905720abc7568ec1042a015445a82a0827321bc3dc87c5006200343988737019e02f49339323011a0aa41578ead03363b04745821500aa091c15081a3116a0f3409c8e4c816302fc05e8d811d8602ec4c98e3501da37a400687310e6e03ac76780cf08ba3a2c058912924ce068c15482b91c9a3ab408380511026091c1c785f725dd02c674580bb017a02fc4c98e3501d63b3c22e807f01da37a402d8d811d8601bc00687350e621cdc0b082511cd205940e285c11c9a1c8449181071daa053476382d501620aa415c82af1d5a3b044098d5f0c362a4a058c0eb1d9e117403f805b0e423b54006873101761cd40b082511cd200c447886d714f21f1c7658ecd0f76547c3178ad680df03ac767850b01623b2415a806f1bd235dc3db885d11560aea15ac2b500df01bc15dc51f1d9501be0588ec901ca38d401e80eb1d9e117428588ab10be1f1403742b58a46142c0588ec901d63b3c6f4851f1d9622ac42f87c502c202fc05d80bd0c76264c71a845d05f502c60758ecf016211ec07bc4051d9503566f4886f0eb638d407488e68163142c0758ecf0162147c2918ecb1cd2035407b8de903cb4b6c07ccf63158903de06a8ecb001a033c05d80ef01da3b0c74c81bf001e0b5c1688ed51d821e341a991a881ab10740b0800d1bd205947268107004502c676380bf017a02c474c8d811d860b5406a8e3501da37a4018805b00fe142c00680cf0a3e148c7658e690396003c3ec87d302ca219c6ff8e4d29c208540838ddf1d9902c605880e7883a37a2058c0eb01623b3a06ac0eb1d9e03940738de91d3202c628f82b51d95024623c8ecc80df039471a80ed01f23a62006c0eb1d9e033c0488ecb01ee38d400680ef01da3b0c74c806f1d92117401e84271da61bfc319887f0f8a03e2037c41d001b03dc71a80eb1d9e0244765847b00de02fc05e8de902fa3a646c08ec3001a03540f280b1044a02fc05e8e991b023b0c0758ecf08f603543298031019e0e4415d886f02c20bec3e387cd201e216444388ab08620ef49d284b10e961a348f393a285f7170401880cf211a023215dc7b90f8a0aec47841e59d863ab40e6904f2645003605f806f017a024476580f702fa3a646c08ec31bd238d40758ecf08ba3b240f2845500de03dc71a80eb1d9e1164766845d1d923a2ca8a8cdd017e02f40488ecb02fa3a646c08ec308f601842bb8881001a12a417d924d0f26106c473879116661ea45ad42fb8a42148c39c8e690d2607149608ed4801b115407b8e3501d63b3c03784591d9a33740488ecb08f6033c05e95c1096624cc76986f71daa286413c86270e721e1c006417d9c6a37a40ef817d041a1ffc17d435d90223a2a17dc0cf1d16067c0de81e881f3033c568808c81ef024403780e501d2039c6f48ec3041a03dc76480f911c218b207cc0eb1d9e01bc0488ecb01ca37a40738e99056a083407b8ec901d23b0c23d80cf017e1edc3df87c110d220ac44380f9096616cc20d8ed311ce402c763818b0ede1e3476a85150d8d0ad628585230b2239a207cc06f01220394073820d01ee3b240748ec301d61a5476740f781ce3a640748ec301ca37a40758ecf1d9611ec03080cf017e02f401b80f91d8a01c430a87b70f821eec429888701ee1bdc37e8ed521fa1bbc76386830382577c4588ec10d2e3b3207bc0eb1d9e039c74c80e91d8611ec03080cf29fa3b347458081037a1a3c05686e91d8e3b5407b8ec0841b3a6454a8de881f303941d780eb08510246037857701d63b3c202851f1d92104476980911c6a039407480e71bd2239c7618e9922ba1bfc3df84ef105622a4766900b2a3e1854335866d0bf600bc01386bb0c063ab44388b5d01262ae2048c0bf00de104476984051d92147c0758ecf019e11740488ec301e603bc74c8de9041a051c76a80f92a3e30ec766878729fa1bdc7a3414788fe296a07ccec901d63b3c22e80871da601bc06780bb0c7203e4766846f08f212bc2d984d312461e4436e855d005e3a2c6a9952b19060d740a38e68841b3a64440887f0f761f143798a2c81f311d466e409180de101476480eb1d9e117404380bf08223b4c28f82f90dfe104c6f480f911ce03542e08f5509de11fc7668ed52a3e15ac31c406f81d63b3c05f80bb017a3b4423e806f0b6a3a64076899301e637a471a8ec300e63b2c048841101ab03ac76780cf1da62b5c37f920a812301bc0398ecb017602f405f80eb1d9e3b442da8e9913262b6c71a4073817602f405f80eb1d9e3b442da8e99132638d40768de9006203cc76180731d9a024422a84a908ba03547648ed5073a4b0c16b844d041a540c20d88dc841b3b3c22e8ec91d860ae41578ead1d82015410985f0812301cc76680bb017a02fc0758ecf0b6a3a644c98e3500fe03b46f4805b01e63b0c23e809105520ae41578ead1d8220148c58ed50d060b5c37e8721274a161c3628884812302ec05e80bf01d63b3c2da8e99132638d40768de90062016c0798ec308fa033c47887c70f9a) (q (ReplayFast.packedGroup 6 0xc476180551d5a37fc85e904f2b890156076819b1c6a00340b080151d9201246f480311d86035c02a841b15ae1ee43e2880901163b04154905881df041401140ed802a3b24316800d02c2005476480491bd23b0c71a806f1d32194c56b87c1110e3d0c768847d2b8216cc100403b81ae566c04640159c6a005401d806f1d3201cc6f4845d01ae058407682a922921f344439051096216cc37b870c81db05840378e9922323b1c0398de900b6117406b807f001a03b40cd90f90f861f3444384b10dee0c4c16788b9038e3a2a076c16100de521474c403b802a37a471a8ec301d2216400a8de91d8638d401d80e988ba1f1c436888111e24c8c9d282a9055e3ab476a8ec10426201417882a31d9a1a0c564403b9d8637a402d845d007a01fc80787bb10a22b5c8ae8dff04ee00ec0748e4d00de3a641c8847b07d622ac1de874b0a16174c0b891e51cd2232474581c50e421a3201dc06f1d320594734803b01d31044765403b872222ac1de850b0bee4de412d40159c6a117401e80e90036011c75684271da617ec0768ec31b6e4c8c01d87c7002a5372076c2bb08ba00f40378e9907ca0e4409e83bd0a2a21546e9885d1da222ac287850b01d7096c73440e982c20392039c47f08fa3b546e98ed080df0584006806f1bd201cc7348163213a3932072c00d1fd5035622e8630815f108c767407380de37a40b0800d00e602ba067c00d015f449420e8ec91d1639340ce90651da2108c2098ecf0dc203842da80b1011f433c71a407380de37a4006807c80df077c0b0806b02d218ec7268105050a01cc03581df041a3b440b48e4d0c76041406c81611d963a2c057806f026a13d4283935b1d9200dc1c88131051a012c71a819f156e18c422e8ecd08aa3d04767406f83ae066c0638ed10386041406c802302b63b247638e8b0dc23b2c082805b0a161474294808f1c6a012c037884b24b61912057c06b03be08340b48e4d0c7604140b08159015e38d429d894a815f3a2c3708ecb1da2070c06c819f006204140ac850b0102016c00680231d92442c55b885f201e3b343e2886121f20b3c6f08ece80e701cc71a806b03be083476881c302d2393431d810501b205844eb90db2a160a140638e8b0a163b2c370819f02e6023e763803100fe016c006910b10be403c3e2886101160b5417182a91d863b54388831280e71cd4398806b03be083476881c302d2393431d810501b2016c0b0804b0916075c745950b050a01cc29d8be680e71b84765850b01023b1c025800d033601bc10f802d071e0fa4807886105aa0b8c7618ed5057e4472037cecb1d82415caef80132689003605d8073011e38d4072848b011e38d40728de901d23b0c0378ed100e63a640e180eb1d9e16d406780d51d8200341608dff0eb602bc3de40d5838616d423e88f9015f20040f7400d811e38d40728de900b603a4761806f1da201cc74c81c301d63b3c2da847d001a033c05e821f05420d4c7458ec701023f72047c06f1da201cc74c80eb1d9e16d423e80cf011e12bc441880103da01cc15a408f81d63b3c22e8ec901de03ac76780bf08aa11649618ecc80e701bc768800d017e02ec05e899301e638d476181071c9a01cc3f9808f05520abc7608e8b0392087c15081a301fe4392047c0730f8e02ec05e80bf132638d40768de9006203bc0758ecf019e452456c808f1d923b3422a92c280e7041c72680bb017a02fc4c98e3501da37a40378ed1001a403c3dd886f02ca39a4085825b01aa142c765807329c202ba083c0bb017a02fc4c98e3501da37a401880f300de3b4400687310e6e03ac76781071d16072409c817d042a204c1c7825111ce091411f85f70c120aa4764845d22924d4c1de4251801a05f410a80bb017a02fc4c98e3500fe03b46f4803101e63b0c0758ecf00de3b4423e88510a2e1ee416a82d705a21f147638ed51d8220a41a982a10d2e0aa456c8ecc82fb02ec05e80bf132638d403f80ed1bd200c40798ec301d63b3c0378ed108fa033c6ff8ead10a2145c15c87b905ae0b443e28ed51d822b6404782791d9904e60798ec3017602f405f89931c6a03b46f480eb1d9e01440298dff1d5a3b2442882b9209e4522077c06f001a1cdc2b740d58216149c12d40af815e3b32058c45d1e7a43e2037c00d00de02c474c817d01aa3b241288de9027200dca6582fb1c6a02c474c8e8b033a3934025800d020e03bc474959e85f702c415acad11d3109460588e9901ca38d456880eb1d9e039471a80d51d9243e43e4880101de003403780b11d3205f439a8731019e02ec03d8a9f03d20944734814314fd03be06a8ec901623a640758ecf03363a2c15a80ef01ca3b0c71a803d08ba43e47da87cd110e4e9476a8aa11d8e0b544b28fd708f60aee2098eca856b066c06a8ec9001a01bc0588e9902fa37a409c8247806e532a0e6c197020239a206ac0d501cd05f60e081bf1d8e24ec734415f8a6a3a2a06ac0d501023a2a06ac00d00d602c474c84051d9605f40748ec300b6057c73481bf01d63b3c23d80cf0272013c06a87bb0dd23b040378737048e3b1c0568ed50f4220a206ac06b001a03ac76781cd01aa08548ff424780d602c474c84051d9605f40748ec301d63b3c23d813900b61a3c3db841b01a9057e037800d0176042c0af4139816201bc00687350e6202ec0b082510c75) (ReplayFast.packedGroup 6 0xdc76581bf00b6038400680810202203c844874f006a008445c8ed108fe11e476a8ecd130e451c1d18ec70666014c3d18209005a01440958ead01864d42029c395072e42c201ac0151aee1ef44008037037e003416780351d8e191c2da8ed10936388201ac00d05b641cc0cd819f1c6a0afc7e040238006061474c81751cd206fc0c38de900b63b3c070801508f616442878ed10046106c7458081001221840298ec3006a38d4018819f2995014e00680ad05aa3b544c38ec6806b000c0c38de900b6061474c81751cd206fc76780e10b22143c768802308363a2c040847b0012218416781011da60ebc28685110ab201bc00a808d0eb61edc42e87e12112014c756803500ee3b34234839d2a6e15ac12992b280ef0e64a9787f70c2e0c94945884529fe2caa029c1bf2032066c55540099da60f946f48015201e1eec437807100ee38d400488e72b2223d489f85148047000c0ba8e69030a3a6476781871bd211ec1f280e1002a3b2421480371aee0e4476286530f6e1ee43dd87e11d1616442868511037e016c0708081020242243d183250bbe23dc84f883d20be0cda001cecf001a008c0b9800300a5030e006845508ba106471a405380de04d2001c0031d9201ac74c819b1d1606f40b140039d32014c00180ef1cd1000e2028ecb08f6107437a8de9083603840378015037e1644285850f0ab63b443c880c30f7a21bc03880771c6a000c4739591016e0b3c82040c38b4e15740df819b1fe254ec7454053880a3b2c23d841d0dea37a420d80531d320384037800d026603ec08481051d16313c73480810b22142c287855b1da21e442d3855d01863fc40cb819f1c6a45ac2348572818737a400a87bd016e0b3c43780771c6a239c046d0412b21008e767806f002a00340be8ec900a610742028de91d96008c7a18133040e3b4407d8e690a1e030c99a40239d9e37a406e8ecb002a066c0d78e351d1600c443787b70f721fbc3e2808d242e1154766802301de03ec73481c5090e065ca9c8ed082fb05f40c18de882fb01bc09a8015033606bc8948e3482c700541238de8827f283450a8657141d01be0378ecf09ea003428385031d92154429d816308aa04fc0b9d09d1bd105a632b85b8827f005406e80371aee1ee43e08847110e04fc1dd83c11d960e3c1c984111d9a3b4ca8f81470bf63b5475691470c7e204a0b1c5071d9201bc76784f5002a05a4765839102e605f46f4803702c635da0bec551001a42720b9c5071d921544006845d1c6a10bc02584191d32066c74581731fd637a20b9c1bd002a091a0b4c54f0aa2141c76484f5002a003420984111bd23b4c06e80371aee1edc3dc87c10fde211c443816908ba115c71a8ecd085e10646ae8e99033604a42ae8e8b26b641940de81cc82d3005450a83c1028e00bc32b86611daa283c3658a1282c7392c3dc41319d96103c6f4406f8a0e3b240b1806f0a06154429d84210a9e3b4c0988173224605a20b9cecd002a00bc50a8a4108b610b471a8a35232e167c54841699da61e4c4388806826315cc09841638a0e3b2403784f5002a003424684d10846154429d84210816153c6f485e71da63b2c1c883bf1d5a058c7a0942f267202bc3c98503002a1464734850f1da2062c763875d10262cc40554163884637a400a84f50a0e3b24037800d091a1084769840b1d960e441df8ead00a213442f390f6826300542d38a1d1da103b63c99464811700bc6a0406f88aa01bc0458e98815f288c5d58a28811713d421185071bd23b2406c8037002a102c0388ecb0f72211c09f406f88aa13d400a83cf0a763b240b88e69084610842058de91da63b2c01b813f10aa216c42e84870f82568c76888e11daa374c761401580de3a640b080151d9e172c10080ed1c6a02bc6f48031002a3b3c0378e99001a1084205841702621bdc25e808b0e2602d476188e71d8e0b54a818159855204e615782b91d82154c756408b802a3b3c26086f71d923b2c769819b01da38d40578de9006203440378e991daa145424495a310be219443387c5119e1f04046808b15ae214422d82a91d86379c766913d0aa6179c76382db04861b0c341942e8263005476784171d92102c765839108423b4c0cd806f1d32172c0768e35015e37a40b0813115ae1c34761413181da38d40578de90062034400a8ecf001a1edc3dc885d0f8a47ec0468ed508aa124c268410783063a62076c06f1d3203b40d78e4d015e37a40b28e69002a077476740af802a02ba076c0151d9e01bc74c8161001a03b42e581fe81db3fe46f480151d9e01bc74c816103a239a40b291431c9900560b0800d01da01bc74c810703fa00540b090cf00de3a640e88e6901da05846f481651c9a042e2a58134820f01bc74c8161040203b600a806f1d32058400681af1c9a03b46f481651cd20744102806f0b9a3a62076cff90029015676594e107de3b341d3851480930b6c56a4015802a3b2420280151d92106c71a806f1d32041c74581d51da201240768e69002a3b246f481651c9a141c08081d31d8e0154039805d01ae01fc0b08ed3021604d40cd90570e22144c7604049802a3b240b0800d0091042e76a85150df21fe2083c05500de3a640b085cd0c8103b602a80ed036e01bc74c81d102c214c2076c0151d920584077405581da066c71a800d02c2005476480491bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x10147658de901ba0024440847b1da6013c0068469014649741ce85b30f36557425995c10df23b0c3ca8ed5247a14fc24c9066810f1a0c0cd8e8b004600340d9825505223b048898ec70f0a0e1201ec0ff033a4cb4862403b89360e8c22986831aba11540118e4d0b5200f40ea81db0ffa1fec4018e8b1d323b1c3f887c5110e0674862808d22260d247678ec114f612bc23f8ed48073008c72681d102be3a62009d0a500e100160118e4d01a2004c6f48ecf01ae008c7268039010e00540028091121d004e20e8ecf1d9243e43e387df002a44a46f480231c9a00e400984f701a6048c15d90f90f8e216480787c308ba01fc030803b072222ac21883bd0f3e1d2c11586550642406a069c0231c9a034607f8e8a802743e43e387df01ae00e406a8013024900ee23d845d007502c60118e4d002a142c2938b691cd101562028ecb009e11a4006925d073a142c0118e4d002a107420b841b0a7637a47678ed307c600cc06e847b292e01c400887b710ba02c402a8e690a4650da058c01503c902b60118e4d1d16068c6f48015001a3b248948ecf091a102c2e584d11d9610841c8886f1da61edc42e91fb0e1e3b52048c7b91fa244d203ec0231c9a00542118de9006603648118ecb084637a406c80231c9a00cc74581bd033a128c215801503d6105c03885351d921edc3dd88ed10ba1f8403e880f221639a40ec86e0811b008c726845508ce4cbc71a407d801a378424680231c9a1fcc862807d1d863614174834e80fb06f40068de100fa3b54046840b1d9502360de808100c21224056407d802a0bac76180df03d101ae287817e807b008c726801503b207547348e991d1606742c740379aee41fc4f240238006008c2ab810a8047000c2d980150336008c71a804b035e3a6474581bd007a3b2401b8ecf01c207ac3ff87bb1aee37a40c380e4807b000c2e480231c6a06bc74c8e8b037a02040cd80030b66005476780e103d61ffc40187bb110e00f4765806108f63f8c20e8de90eb6551c01884b305fa3ab40268ec2807b10240118e35035e3a6474581bd000616cc00a819b1d9e03840f58803110e1ffc3dd806b0eb6551c7568031009a101c473403188aa11a404884ae8047000c2d9803d1bd200c40118e98806f17240014031807a00dc764819b000607cc74580311cd215040b840318b9637a4068805b00fe16cc76780311da601f4029847b080e3b2a03ecde9002a1edc4374053838a00543f087ef11723fbc90682cf06de0d241c18ec68063071401880d1002a030c437845508b21edc3e08ecd0fde221ca9d855d25862c0c23b8ed50df212ca01ec037083a3b2201bc03701a2034c0838de8806f066c00185b3007a39a401b842308263b3c765847b016100de0cd85b3002a37a48948ecf0b963a6401b858e807b000c0cd85b3002a0034082817520ca3b4403e8de922523b3c2e58e9903862bb201bc7ff006b1eec4374003802a000c01a8ec9006e014c0cd808d08aa119c71a803d00de030e43780d1224d0236029819b000600dc2468015001a13440468e350186109438c8de91d86056448740c39da6000c01b848d001a13440468e3500a6066c01a8ec9002a102c7658391084637a4437890f0f6e0aa442e91fb1daa1c4c09c8ec2811b1bdc0298003006e00d476491d1035e0aa474c87150e363a2c0de8ed30e1e3b0c0408ed501be0b5c60b837b0261014e01b8003001a014c233841880a7000c029806f884637a2029ce35000600dc246800d00a601bc38a84d080df005443787b90f8a034401a8ec9007a1154276926680a738d40018037091a00d4764808d01d2014c00a806b006a000c01b848d00de003406184c10bce4de2074ce8b002a21bc3db87e1020a39a4407850b00523b4c42e806b000600dc24680351d92239cac880e90982179c389844d1daa2a3cad1951f1d9503a600a8003006e1234037800d0187134422a92670552190a046c06b00de02349b49590811b000c01b848d006a3b24037936900a73b4c71a801510de1ee43e2800d1d5a17ec02984550982499c99182a905663b0c5948d8480a7134435486f70cdd00de01a8ec9000601bc0068ecd00a6041403e8de9084205d476980370266012c028808d1c6900de01a8ec9001a014c03e8de9006e3b3400a819b018638d443780d108b6449a061c053020a05d48328ed11d9a000c2058ecb09021084769800d00fa37a401a8ec9002a06bc74c8e8b0ae203642af8ec5138a145432e88e70e2628ca029c003084239a40298ecc811b3ab4ac885fb1d0d014e001801508163b2c02994e100bb03e443140538006102c76584231bd2017401a8ec900de142c2878ed10922014c0cd80771d3206140a6895480ef00dc8394053800612442058ecb090200d476484231bd200dc7698393010a003402987b710ba214ca9786150a2a23f476380771d321a3c76191530e261a0c10e84d080ef06147a140539bd2005403a886f11ce564480c8e34806b105c0014023802a21bc3de880106b900860e18015110620041f840039d9e005400680030a8e06140c381751d3237a473480231d9610142088ec91da635dc3df87bb105600d47688e8b00423b0c47386ff01d2402c71a8ec70096209c4c38ed4806b00546bb87c1110e1ef440080e10b6a11f42c790510336030a010c0151aee1ee442387b70fc2) (q (ReplayFast.packedGroup 6 0xfc885803990c6219c7b187c100c64e7a018ce690042105c767402188aa004476680091d32003422c84571c6a3b2440a925d03363a2c01080dd01cd00860e280231c9a03f476580091d32004476680210fc61f943f883df032e0b3c2af8ed103aa264c24f8ed505ae0b7476182bf1d8100860118e4d01fa00447668ecb090201840048e99010a005499a8ed103aa10746f4803300e2014c3db4009804200e476785b500223b3400a80091d9600c47648037158100c607b800980620024764403180223b341cc802100723b3c2da80e10906005422b8037095e37a44408043201e02e2004c039007638d40108ecf0b6a03840e18015001a107420d80090ffe220401881ea807300840e180111d9a008c7268015082e3b2401f80390846102c6f48ecb01b201c43dd83de807300e403740438042008c287806b00b500e605480231c9a105c764803f00223b340108483002a01c43db840b1d963b142438e690842010c01c8ed31d8605e428a403980223b34a7880388087003416a82d71d8e433476a4031833600c48b5402180423b4201dc0231c9a069c002402180423b2c0088ecd00463934021804d0076142c29194e1010e39a2026c0231c9a010c764803f00223b340108ecb0732120400a85b30b7a15542ab8ecf01c2115c01b84af1bd22204213900f10b23b4c21883bd0c2a17dc0b484c5027d010e0088ecd00423b2c1cc848100c2008c7268015001a105c20e841b1d9e37a476980e1006601c400487b710ba0fac28a89871d8e0704aef8ec11bd607647458e69033a41ca01dc0111d9a0084765848100c202140118e4d002a0034764803b0922108c2108de91da60364762906f0a2a1edc56588b9059e03340ec8e8b1cd2067403b403b9d92004476680211d960e6424080151d9e038422b803b084e37a46bb8ec50f6e1f04429888726ae10d4319855d0d4a169c3c08ed480773b247658ed31d1600447668ecf08ae03840118e4d007e0e642408061010a005400680ff033a001471a80431852051c01d8ec31daa3ab41758987257617ec76388552596415c3cf86831d82082415f82a2808706740de888310023f2201dc0111d9a115c00686331852051c37b8ec31daa0bac18a402180223b3404280231c9a00542028ec9007e0e4c2058ecf01c211e422b8413082237a47698d7725de1edc3e085fb0fde214c4438ead086a53f461486831d16198c761843701fe06f4862880d0fee0a1c7604011804639340268e99002238d40d3804f0009004602184671d9e013474c803b1da216d423e80111d96038422a84af082600846f4403b80223b2c0268e990086119c76780e10046393428f84130822547c7458de90a6a15746ac803b0b6621c42d34011809a3a6402184671d9e03840118e4d00223b2401f801500c211ec745808101fe06f40ce8073117202dc3ed8ff1210901ce046807d00e6003416780cd03b63b1c17182db05aa3b547618697057e0284151407d8086119c767804d00fa3a62039c04308ce3b3c0268e9901c2008c7268015092e01ca043cf652979010e0268e99004639340218ecb1aba15742098e8b0a6a37a2021c0871bd2010c046c04d004606ca043c04f1d9e11ec0088ec9072201840438577009a3a6407080231c9a00fc21580151aee3b143db885d0fde22ac3a58e8b010203fc0de819d0fba065c862879f1e4a136c18f85df1f29021e0268e99009e3b3c03ec0e10046393400a80739da2070c2da90b900223b2400a87ff0f7635dc6f482bb0ff600540088ec90ffe1eec6bb8de9201e3b440268e99004622ac035848700b7033c734404f809a3a64205807c809b008c72680111d9200fc00a800d010e38d402d848d08ce172c20584d11d96108c21080611bd23b4c02782cf0e1e3b549dd85152b4612244c18ec5014e37a400a900f10ce21843e080db00ea3b0c0268de6809f016c246840b1d96004476480231c9a0054006825521663b443708e8b1cd2143c07f804f2669016e0088ec9002a0034767808f011a37a402d80dd1aee1edc3f78091015a3b2c24a83a3016239a403980cd04aa06ec0e98ed11d164984763847d184e0b8c16d836f1daa1a5c0cc80c38aba114a039c0151d9e023c04680ad1d9612542088ed3016239a40088ec91bd235dc3df882b0f76037402d82cf00e63b0c47386ff061101ce063800d00e60ba46c28ec72bfa3b02056c08f015a39a4058c17b03a20572056c47b011e024400a80111d9202346f48d770f6e1f843dd80dd00b6003499a8ed104aa3a2c1678081038a2182048c0231c9a03ec07e80ea811f00447648015011e1edc6bb8de9011b0634046408f8a160044764885d0fc222ac765851f01623b42046c08f010f008c0088e4d1d16068c00284231bd23b2401f8015018611540564055a66a143c027c7eb10ce442a008c0231c9a004471a8417000a068c7454011873a008c7268015001a11a402780a3033610746f48033082e3b3c06e80710f723f4400883e309ea0344092401188360034234925d292e0044043808d0836105c767841d00aa10147658de901ba002446f847b1da611a424b84991da250dc76a85150c96477437c82490d061afa043c41b001a11a492e9497002200540118e4d083a37a401984171d9e037403887b7009e028c1ce92c5089a50dc0128086811b106c20b8ecf083a) (ReplayFast.packedGroup 6 0x16604385510a9e276401d80410a7627340468901120e1ebc047866100b1023e2a889cd13fd01661af88bd27460d9402c89f2811b1d9c79880ae810f08944e6855113fe15444ec82310aa226fa02cc9d32696296417c8af9141d00ee37b854b0a9e1e74020808700b200ec2f585510dba1d5c047808d0c91023e020803b0e8201643b08909116e1544047836d1c1215dc9c48090811f01642a889d90eae01042f586dd0c92092c01d87410ec223fc41d8bd513d1023612589d90e821d8448488b711fe20ec480889d011a0db45ea89ec811b1b04704842b0aee3c9c9c48a2f2aaa283202cc5510cce198403e89c88077010401d853b0aa228ac4ec836513a21b4c980403b8aa21dbc39e803b011a1d8447f8f33011e027402c8257233a2844a2d8a3e80b30f5429d855114162894a2d80591445027604783d50e7a02343b088ff1e661dbc01d8551224619d404e85e5284646743518a0f25f2010c518409d8ede152c29d85511416288caaa8a1d28bd023e047876f00761544048c02713e9023e39e808d0ec223fc7998901113a1dbc01d853b0aa22834510942304ae46743518a3d1476456caaa842b233502363b7803b0e7a14ec2a8802f0cb6198403e8a0d147655542f58a2f0eca280c26d8a2080fb0f54383403b8e7a152c29d8551095200ec03e86611ce2288203ec4a90e7a1d84a528901120e24242bb8a1d0b0621d43d788b7232e24ac4949585085611840d58378807712a45ce853b0aa20f5438394a50076160c512807d1445021e1ea807d8cea448a03bd42b198501d6a918fbf058d01cea0c860c80e31d143a58d9880df0b146f7406b8a2a278a008c79b00221aac52b406384663af2008c01100c602742b9873723be3242008c43d00d611143cb806f0e220c2c554871703b651d42ce83590d0a0cfca9180412a3e0044002406f80de11040388f77005a377c04e940480e30b34163809d052600b2037c06b0882006c1948dbf28ea1e4c5bd406b9132322a031c18f08e2512c55e84b880c31a9c28d8f8d050610ac490835a80bb1a9c12c405baa164e6c2844055950e3252029c119022e2f22027c5e502ee08ec11e94ad089200b2026c5770be1012626b8a0280871d041ed87071efe4954251842b1f0900ee35388ae8073093c002403781c613cc348403581320b22011d529273615ba010c311048208b4a2b802106ca008c019c2ff15c5008e19f8eb08043515c9fc94830042008c019816116c20d9c5c4893d0ece18dc0138b808067008ca41802128ae4fe4116846304820c441a38ebd1d62278449e8b6117122504391811d0ece159408d8113120217642eb842129763ae42548f82804708b401094830482152c3b3890108c60c4461785410aae0d1c75884d913c254145b040218292520a008c0111a8100561338757257d00262a289cd2906151400494970c1a178c62589cd16360cfcac84009883a002430940138012107449340098012011c6ed841d0c150046a7782de801310742a38008801b362474e40099912369c89180290556011c2a290cf1fd602fc0788475089a433c0208d410026380c590824f190500160118e4d002637a4019800500123a640088ecd010a0054006840b082210147678ed31d9203746bb803708ae0e4c97787b70f8217ec42988871d5a22c49ab94fd1852051c341855d0cc63b0c76a84371ab6127405a8ed11d8e15fc02440138826001600280091d32077401040058026002474c819b000a38d476780210072037401a403980223b340188ecb29c2219c3e0801300123a640cd80051c6a00840118e4d002a48a401ad02f1bd1004e01880211d96002474c80111d9a008c726801500723b3c01a8f531bd200cc06e8012806b002474c802103a200342d98f5b00723b3c0088ecd1d96120401a8de88073002474c85cb00123a6401081d1001a05ec0ff403580123a640088ecd0046393400a803301ba00dc0388ec90f82221c257845508b2205471a40318062142c0048e99004207440088ecd0046393400a800d04b605ec0868f4303fe3a2c76885750abe26dc2a5825c8063142c0048e99004207440088ecd0046393400a819b006237a4019817b01223a2c01a85c10b963b4476781c90abe0374a73403580123a6400682048063142c0048e992152008676580091d32003473480210062143c768818d1e86066c8678e3508460012018ce6900223b3476594e1002a0172010ce691d96004476680231c9a00546f48033004200e4a704021807637a40108e691d96142c2878ed100123a642e081d50046393401980111d9a3b2c1cc8481002a00c476780dd00e21edc3e0885d10a6221ca9788b3086a010c25840319d96002474c80111d9a00547ab80310aba11ac4598e35006a21b201dc0231c9a37a401980211cd203f40088ecd1d960e6424080091d320054764805500763b4428585c1009a3b3c7ab855d116621b480787bb10b254bc03a83bd0cb2294a026c0091d3207540088ecd090200546bb80dd0f6e1f047628853110e22c49ab94fd00871a942ae939d1da900c60048e990b82075476580111d9a00342488f5728ca1344210855d1da622cc43686d9201e1454a9740218046393473480fd00223b34765848100123a6400a800d08aa008476780311d92108c6f480551da2075424885c509a200ec28580ec8077))) (q (ReplayFast.packedGroup 6 0x2e0a074c89d004e010407482b101f71b3c0338ce881d3227402080e101d232b4367806719f503a61af8bec818b0134060802719d6038467e404d80924e340138001009a33ac5c080fb05610136024938d11fe20ec0608041000201345c48c7317e60d7c659829701d1013647f8895016603040208001009a031407d8b73170e25c45de81df1f46273a07dc0b300820314480889d11fe030403380fb18e1019e0338f2681f7010414b883b01d20302026c0c10092010405980fb17ba2de448488b711fe225441d8f330ebe15441a28137178a4c0448f8143177a1c7c5e68bf106961e4c1be8e6b17f60a54026938881f702cc48487ed11fe225441d89011062030402493270ebe0d7c62d89630aa20c741a29301026e49c40a18bbd06da0cec658824b01f639e421386b5084237740888335066205ac25281e1099d03ee1af80b30cae1984297821919750306024804100022e140608d0b0d9e3aaa076c35f17dd0306024802719ce15740768cf901824c4c9c640ed809234346378001170a01047968bef11fe0d7c7998caf01da24d468c40ed809201040138001170a15444fc8d0d19ce31bc7968909116e4c9c5f7835f195e03b40f081e7120e1ebc18e88ff12de25cc36987931a2234542e98657255a40c49c4833d108a0edc1d8822b0af61ac42708fe481db56148e78d150f263462074c35906b60db418d9271006103863a08fb72835019e21585c2809314ec024806700820384684892f0cae19846a186871a990386020800101c233f45c180ed01c21cf402086871a02174c32b80270bee2fb485b884081c31cf40248041076a4ab44b38fad120226b445e888b0a020cbc5fd868717ed01260338027008200042fb8cf719d62e04635853b19ca3eb447f8f33009232ac1b8891d296215dc674870119de195c3d9884080931b3c674857d00921cd40d64067804e01041fd853b01c2019c9568d2a81c3010407087930a760fec07480fb06be1e4c080892f0cae198469f4101808217dc3af8c211a0a04046568d01095240c46298b4c81f73ea44978bec81d3009c5f5802718d614ec3af85f700820fec01387931aae1d0c3b1890111163394677936d19d229c47d040e1804e00045c0804107f6133432b892f0a7630ba062c37d0c36277c5284001800203ec7874001913e057c0b1853b000100f63328661163100061b280010cc2195c0b182a917f60864266400181f6058c15480a5007a1d7c1b28c0d261e0db400083570e6e38740138345025a321a000c0fb06ca058c15480a5007a30342d38f1517e61cf41b4800113b204dc7908e771ef6128c2138167018900f6272861b0342387445a4001869213d40b0812d000203a48e540018e7a1d8c48488b717e630342d3930f1e6a395c1718bef04de2fc43d483751efa45e4a8980e1000200f20b1c0fb055230440b1836906ca2fcc1548bef1c3e30ba0b1c1650552058c330802706ca30bc4978bea82cb010434380270bee059432b9031045e21020b2c5f71a0233bc530892e82c72c6433280271a0a24bc67940fb86ca4c2407d8767121222dc48387af0ede0da4154896b128e250c341802717d61e4c5fd833d06f24e2457c958505ae544c0f081e7056e1f5c818862a82bf0aa452b41599c9e39b40b28dec829b046c1224149808230fa0a3cf3311a21dd4a468dd0827f4184166400d870a003209cd46100db02cc036411b805617cc14a811a826701041b14131805a22d48ef4125a9360912091cd810369046e34e8ab10d41045e4da8663098d043608a93c88217088c05241098ef2242c6cc4107aa464dec1634105826a433c0c181b480a726c40298a81023a29aa007c24f063a1d342e9823124ea22ec462883b118e205c41c83370676188c312827f0502327c0e582e30d5e0c040b2800e820745f4043856104c104062f68a391add03fe6f182391d2d03f612f835481f70d945f940f98bca1a7425d85ef157d03de21f950081df231c31240ed9a0a2c2c331903b120223fc45e889d1e662fb4a0092750d9e1744392895119f503ae2718119023a2922074c4e524da15bc074839d266e29d487640e9a38e1aaa02cc0591d05039e29689c081cb0c1455940dd8e82495206dd3772ae501c639f8070812b02543d2400b8dbe002a06cc7470ee5035e081887081ab04ec1b940d38bc6525c03983fd1395034661a8bf2819f17940bb94ad1bbd02e65a38c9c816f176c93b403796aa0a443658c3d2aa20c0c3c994af0ce2367c01b8a5e81630cfc01c40af878e4a32056c30b1579013e027814e81530cec41d88ba814f04741268f1a81431ab432d8ba6813b26cc53640919cca2122047c54f1a4a02742a780310a76023c68b8403012102763c980310a9614ec2a78551011e02742dd8d4b1a2e136c2bc84bf19ea12a496f8c7c813b153ca4140919a2e2ef463e408f8a9e152c698408d8dc625d2043d185177900c62a8854f140e15440188a05010e01f42a8808d13fe195c10c8a00811b021c03e8551016627fa043c0870aa2010401d89fe810f14ec2a88041004e180c10c876711fe276404389e913f228046bc89fa810f4c04367816c80b30044534403b8bca5322018c5510a9627f429d854f0aa2010401d808700b202341ea85e50c1616fc2088a01068e27e401889e9049e26fa046c08d120222f44ff93a31401) (q (ReplayFast.packedGroup 6 0x4c3cd867d0f2601ac24885ad002213ac49c857280d719f43c980090026034ca3a89850f2e002424f849b0cfa525c00980d30de206541a3806b00823502009c1950f3619f43c980090b4e065c0cf8013010a068c2d7849f0f2e03bc1a3806b1a8200bc754855b0b0200c20d1c0090f361e4c2d3867d292e1cd4194860d0c1605cc6ef8924833f1e4c004819d0cfa525c3cd94750b5e519424d849f28fe1bc20cbc1d50f36134c2d380ef0405065600487930f36151c2d38a9b065213cc0ca4085a6e6192c24f85ae80271e6c24d819d0b5d0026042867d292e002406982648013021433e8013001106363768fe6802702140c6879700820cfc33e8013032d06761948a9a831b08f433e9497057a0d6c39a860b078e0d6c39a87311bb1021633e808500e6182c30683c7031a3efc6df4199a86e290a0c6c67d010a182c0c68797080a1074325871100820cfc0cbc8e71635063633e80850c160f1c03989030f26525c3cd81970c3210046c688b50f2e06320cbc67d0c160f1c0398dbe810b1cd41ab87930c321cd42f1872d0e66240c3c9867d292e1e6c21c8c3b0f2e15b4042418d8872021602086f10109062e0c38ae282cf2f641278af08283004402c8903256e10eca3a92851045040e1b38a9881df05044718a9a815f1794a568a1680ff040c68280a901de341c3c88d09015e1a8c35386ad1a0634042f294df2a4601fa057c0ef1a0e02a42a28cf90cfe1e44684879919fa160c0818b0b18da341447d89191236232c3d781671a021d4ca2d8ce509520cf4382827d2802178c03980e5015e4c1445a873907ce0fe420685af1c01059e0818d050cba18f419e8d0315ce3392077c0a900822fb41af8cad031a30ba054ccff010e341c02080a91a1203bc68085eb020634143308c6d0e861d8c48387af004e2fb41b28b8306be32b4367829714aa2a3414440ef820634143308c6d0e861d8c48388cd0df62c2a054c0871a0e059c67f40878f2233fc3cc8d0918da2fb418e8cfd0ab215144fb8cf906ce021c3b687ad153a32b41b68357124a0d6439b832929d615bc5e984d304a9003e18e86550e9a093c007823101c2406c05488bb0a1a03ba081c793185e1e6c6848cfd020615dc2be8cfb032e08940c58cff047a2fb41af85dd1959065e3cb8d07032e273467f41978f2e341c0c7c79b0001040e3cb8d071a12040c6808b0b0cbe3cd498786a313de0db4a599400831b00949e0418b83161e5c683418b820640c4680410397da040c68194010606507a081c6830f2e0104683408799f22fb418e8cfb010e040c21585d10baa30bca0081771a05061e26f8bc4830b2f2c1278c1c830701449e9417f8f360082086c10d16f105f63af802082f708f44e6404d809a3e0a0bcc04d06f105d602687d0820f4ddc08341738c32062a0b6c7931a4505a65f893c302d205b411a943302e30094020416d9a4e05a43ca816b800234720b4cd270f2234920b3c7950001059698a8b8681b3291422540a387460eac328401d823a036200ac1650eae1d446a0865d0e5a1cbc19f80392a46036c9bb80152a12099434e80bd003a028c0b383cb1e2d059e8f1868082cb1d4456941638ea20d8a0afcda91686093c64b415386be318401c8afe82033c5430e8f0481534e8c12780a881f30d9c56640eb8bb61a9432e944c81c31964a1a409b822a4a6404d895a810b0e2476c8d40810712ac4c54081852e153407c404d928e4e140268041010225fc04183671261020e0129386810301344ae87430082020c4c68081010a19843b18901113a057c367897722ea15a44b684db0a7625ca041c79b010601040264083809a020c000897e8107251c041893106be258c0129384809b0134498808386ce251a026c9910f3201349c2894680ff1d4c9f8404d82be03ac02680e10f22230c03f869b020101fe461808100fe020c0648e251c2206dc14b81f108a6153c6634101809a03ac07087910f2e230c040807f010638947178e11036e0a5c14788431ab238c4715838b17a23f6471493171c461dc428789a281c3013446180eb02020a5c9cb8451089e240c064881f01d61e440704101809a20b2070c97b01c225a2075c04d010201fc041815f036e1b3c46181b51c4a0a4c147815311c6058c4f381010f2203aa080c8c30102020c03f8e25051e054c0db88c3036a0204041807f1c4a0a4c14788e302c6331c99b810082c707d409584471ebd054e0da8791087a07d407581010a8a2552080c1b5036e50dc2b792130e6e0b3456f835681d714f4074c1b526b607542a4404d8f220132046d1bb052e0ca41ac8381011901363cb809f009a263407480eb12f6021403f810110e6054a074c081010a26ac4d4899b01d2462429e88731f722672075c04d131a024c04c809f12f6020404180eb2376170c14b8735065221342568e8d06b20b944c38e850b6a3a3a075c08501d6265c9548998809b25ec4c6809f009a057e4b1835f128d01363678969131201344ca4153a30225a2080c97711360204042856712ad03ae040808500fe4604026887327b6269a074c081010a01fc4d789a9134646048c6904c81c326544c6808500fe4604026887311362682062c11913b1030607589be809b021403f808323624602024c4e909ca139c08d815300590006024804d0182009c000938d120203140748b8101c2) (ReplayFast.packedGroup 6 0x21607387b0809b3c1c13a8df2806f00dc2a28037010a153c0b48d0b00fe013468d808706a215644fd4087806e1e5c69181690d461ab43538d1f1a42516c4de8672810b01340b480371a16346c5f88c710b0602144fd8f930a9e021a042c559006d01363cc8037806e349c3c9804c806f037c1b5804d1a4a010401b82a9010a347201bc0df1a3a03dc077804d1a4a01043b7836b022a19f401285e50a7e2b1c19f803718c62c040c887a7000903de07780df1a4a0104026836b1a3a31c408a8b0f006e1ecc68f40ef81be3494020804d06d602145d240df9a4a063c02640a1804a0022026cd25008201346918d1d014203bc69280010cc20bb43ca87631a4e241c4668c71161e1bec07b86a3070e49ec1b680df196102866928d1d0cc2349468e800105da4cfc35180210f2a349c05080f79a3e536c11a404d86d64f0c0128234807f00fc1d781110aa21424980804908aa0132042c5e5010903be0b28d2281bf298c02040d98a961e7206bc05d0349022e30e808a809b0474089804c819f235c26b859881370a5c04d406b8cfa525c035814f019e448a003c041000e1d7c09c80072792035ca6f878306b1035e003829714ad02361938d70800f1e4c0038047808e1d7c01089cd00bf3ef48b68f77091e00b2023c0410d06066c3af82a9004a0a5c369803318660b2c92f868116960cfc54693791dc6390400282d9041e0e846fd8047026100ce04980990119001e3ca800107da001c0078b79008217940bd89cd047617c464987810656537c5eb8eda800f00cc0208b79022a046c0038ff301ae1d7c19f80050f2a1e4c0cd807f00be273411280d901a2062c3a18765121222dc48387af120220c418e8331168a0fd4158811d02f103665e280b186be316a019c79500020fb2003c041001e02f406586e5006602c406f85e529be46dc14d80d918121f3c5eb81b7000e416415340df80821b9401980b10f2605f2058c0cb187a0a44951869f25ee501c4ad403380821b943c98795144e2de408a8c3d0522256c1228051238d003e3ca807f001e00040198bf5001e00040198d29001e000405880330e761d94480889d11161d6406f80ef2091037e007800100660d7c3ac80df1b0645fc66540df801e0004019836701ee1cec3b280b119da0d7c37b876f270605a406f80f922fe0f5a07cc8ff10760c74a87863681bf1d5c8bf84c880671cec3ab800f01ee1d94058875901f22fcc02080df00662faa06fc6f7129900ce48488b7271256140e189070f5e24044458875067a2be4351951305ae037c8db894317de10ac0ba91e9230200cc8af40f98162003c39d875701ee1d9447f883b1202227444580410eb21cc407c84f909f62efc1d781210e0e05241af8365065a03ec0b1950f0c6e03448dd8b8881f733ac65580fb1701058e4ac863718e505266868ce712de18da07cc9cd044a135468887290cb613dc68689bb19cd03de7ba800f000202c407b87931a460d7c8bf8cba81ef1d6439d84d701ee1e4c4e68bfb044a1d943948367120223fc445889506be13e41d787071a5e34540a48c7a81ef135c3ac873b0eca2404445889d09f234a4077cced1a1e15e44bc8f268163003c00087590e7603bc05884d701ee1d9448089091116227445b84f9075e34a426b816a81ef003c07780b109ae1d6439d879317f61d9448088ff1212222c44e8895116e13e427d83af02421c1c0b1835f01ee052468a40f786723232058c041016205b2077c00f008202c400087590e7603e43b289011212222c44e88b701de478427c83af01ee05ae19c8d0e81ef05ac00740ef8e76003c3b2890111160104058876f01de0ebc824816881df03e400780410162115434180010eb21cec39687070c221d8411289011116227407b80ef23d23de401f81971efe3c9c25392ca81df1c1c3b08901111603bc0888bef153e0d948e38b8481ef242445b8901113a222c1b380ef032e03dc5f741978ede05a207cc00f008202c43ac873b17e61d94480888b20260ebc07c836702c71d4400780410eae1cb439891230a560cfc00280d1149e0a64261877b121903e60008d2881631cb439792f90f0e46ca00ac361014a1782007c75117fa1d443ab8d410eb21cc400780b1002a364464e8365176a03e46aa835f196646ec6d8917f0d4a176cabd8da081f31d4408a80f8802b00543a89482802b00543a88c14802b005405887510eae35043ac873b0e6246ec8bf8d6d1a8e1a942ed8163063a236447b88d711924a6c31e838c82c7323c64a86291905015602a8ca4802b003c3a88015290604542a68162802b1d4400a836714ce02941b040158162003c3a88115156a005426e40b18ea202c43c98d7c8163003c3a887571a821d6439d87310f262c646538d95063a13540cb80b11b9e176c46c88f70e56235c41e88911f3a13ec1b2836d27ba2f041aa917f022a0a0c6d2926f1ac102c63a88ca716321d5c6a0870b0161065e3a885f4802b1bdc00a400f801e1d4469d400f801e065c3a887571a821d644b08d6d22fe1d443ab8d4112c2067426a8c36833b1d443ac8cce801f003c3a88912801f1d4463e87510eae350400781978ea22c6a0cac08f0ab5018e1208062829325c48bc8bbd221e3dfa077d1e90e522aba069c39f0d9102164c0866880d700240a4401380124f22006c5bb001900260ce800928ea)))) (q (q (ReplayFast.packedGroup 6 0x10140c0818912fa4dcc087405d808201349468675010a009c3af8311067e016e20e88e6809b01042f594550ce22d5403990590ce252bcaa8839d28aa2d5410986cb0f260a4415e871d08ca16ac04380e2807f0c6410882aa807b00049fc40278082009c2318ae318620d9c0128a4a804f00045894023858e01dc1654001804600043cd803d00fe016c02680410002001c0138cf701de40ec480889d007e1b3c2e18beb006e10ac620913b0b1227d42a18ce6807f016c0138c6b000e00fc584405b80fe0ed43f380010f3600f2016c3c9005901569ad8036809b00042fb80438ebe05fa01fc5f70002009c3a1875f0f36008401f835f17f6010c112922d17d60ed42a5940080870004020879b0ebe0d7c5fd83230e8619943b188ff1076241c466833f070a2ffc5ca927b0df60cdc3518bf70496010cab6403f80021e6c65d87430cca1d7c059800100821e6c3b18901117a00840138cab12be2f74523927505ea08c41d885d9280200fc391404384d6252414893628077074c56f85e8806335f45b38d60805f00cc1a6402d87ba27c200bceff1df6157c7494015802e1e5c5f7835f195e00b4687803b1a26175468a802f19ce2c3400a8663284a23ac45d88d10062346435380610d1224fc01b403b82de00bc00b87991a1a03b465782970d9e046c5f7802d1a1e34540b7802f19ce2c3462a80150cc60be44758af8805b05bc01686b7004a3aaa016cd131a2a05bc0178ce7002e00b4686867f007600dc4d287911a3100ee47194fb142d00be0b7802f1a1e045435b402f961a2fbc0188d19002e0d7c1b28367002a32bc5c28a9f11d6027c3cc87971a1a3454331805d005e344c73e829718661b5417c8d110e061a8cab640318f22005a016c799002f345c01689f90aa2345c0188d0f002e2fbc03f80071a3240ec48082f5004e339a018c1cf170a2fbc68b835f06ce32bc0b88a9e802b22f400a80e11a2100be00880951a2a035c689402d805a343c0178bee805b4c9c013801719ce00b42db807e805b1d7c016402f8ebe2734586822502c20d14637802f251a4fac1d780a700fd00be07c8d10805b345c011c54b0001005e33080010f36345200ac0151a2e005c33187971a29005e00b8d0d04620d7c657889d117a49e41b28d13170a0c0c14b85eb0da634543508d1924ea10ac392929d01bd005e00a87991a2d0056118835f195e22f42fb866524f20d946898b8506060a5c36994db1a2a346448886a3070e4cfc1b682f9115900362a7853b001a00dc00b80150a9600b40908022805b005400b83628047152c00a801700aa0d8a00ac54b079e00542848733004646f43e580310a76154402d8343084e516c9bb8005022a2aec00b800d006e0c440ac881b11e6062c0218c348047005c00a81b7013e00ba00ac551002e003429d80150b4e00ec011802c8077005429d803b079e516c50d91bd0eba08542818738805b0e1401640158f26005401d812f025220941e7804d013e052497b404d802e2de200ac00d007600ac1e78b070082005201dc3cf001a00ec031402380460e2201dc09f002e04bc09482a5107e0cac0268385013e005c02683cf00761ce450d802f805e0d82026c551001a14ec02081948077027c29d80170eba516c017945b001a14ec2d38551002e0e24016c3450a4a3bd2011c00100f1005e00680230a9600b41e784c30a12208439984e928b2005c01d81b9244636fc14f82e4805b0f3c011854b001a04a4097804d107e00b4045809f014a110c183882517c9022e01183cf0a9600340268063825e04a431a84730f9e1e74020808e809b0f3c015803b011a488a01dc09f011a0292011c54b001a14ec01185a700760e242a883450b760804753403b809a010401d806c809b008c3ce404b9e623e64033402380460104025854d00d9012e011804b02a20f3c0208421224601b2025c3cf0f2a008c020853b10161544018805b0a660d141008dd70a06012c45a814506b60d5c34c877f0e71008e047800d80460034026806328b604e2031c4e5079e472c1be81291b8a2d7a026d555004600340208757078a0f3c8e5854b09ca0134094881304520052026d55502650036aaa854b0aa214ec02680d9002207ec006405580020f4a026c54b009a027c31a879c809b152c355802328b6555400a802f800229f2011d555005e10840118635290e1a02011d35b005e14ec2a880310a961084213804d087a015433e80230686018c37589550d9a020e02086e680c700bc29d8551079e472c018854b0842109c026843d00aa139403192f7143646f43be818280c701042d083430bee012c5568265000a1df4a9e8605002a0aa404b81fd0b7603fc75240558d024d6c1a187930022008c1bb89550a4a1b42006c041068a0032026c7f516921a02017c4e5079e154429d802f219e0134214951f0ae5013627284670ae500be2a580310a76154401183cf06860154a4381550f96044c07d937726b6001404185371be200bc04580b91be63a84739804d03c6163202ac551068618d429d8023079e15744038e7900820ecc6a0806301b611cc01c81510856329c02a84a301d505561e784210c25052657e813e82430344021891482270f3c29d840b035103ee211815081f34ddc01c40f7815e4f22077c73d2825037e3678036810f17940398c9122461a440cc88b502a9) (q (ReplayFast.packedGroup 6 0xdc39983a9013502be05680b711aa23ac0308c5100c502962bb85a5014a02b63528060814b176caa28014813704c4553860680b30d6c6ce8e10803f1e5c0018a630216027c056809b0282240c02c8329003e089c4c58e108137027c260847080db027c0db8e1103ee171c2e780370a0a4bda02dc4970101012602d86a70091010603680410af2011a048c55d0b6102062ae844e806f15bc01b40798ae200da03ac573006d01ce2c9803680d7165401b40358b4200da018c59f006d00b62788036805713ac01b40198bb61d1405b842d09ae235ca288fca80272aec3ce40118f261e6c00840098b3600da001c7930012000c3cd80128007002429d879b003200243c9800d0c321b3c2e1844b16aa547c0b9808d005600a400f84e7073a11249a184ad0aa2142403c87090682040400140098f26002403386cf003200245aa808d0062053c05385d3058e0b2c016879b06da2ec404c860f06b635a46ae85630069002600c8031058e0b2c01682370f260024035903500ce02641ad8d690e6a158c45a839b12a501ae6b481db13b500263c980190f3600241ad81730e6e240c2ba40098f361e4c00c836d001208dc05385d506b600d618d8035009500c63c9802d00321e6c1b6803100d619f4057406b80962d5404680a70ba608943a2805d00fe0ed430088bb0d9e3ccc03987768063019c00c803106b601ac04c8b6c80d700241938244806b00dc03c8077012e498a016c0310059006600c82bf006206d4033402d9c22019a00cc06700320a5c0048293006200b403a833f1b6e008200cc29700120a4c0188067003200b61608b6d04890066033867904d2023414b8009014e0a4c177879b0f2600b408f833f000a029401082311bfe105400c402d859a02643298009014e08dc732821b0e1200b42bb8621120612841fb80788063074c01887931ad100c6045806700620bbc163803500d644e2018c79b03a600c410287931f4900c60fa87930c3100b6048808d0cee012a009c067002314ec009809f011600442d38903297e512c09f802c8027022c29d8097046e004c05385d50096013c0268015063a00c404d803701020ee204dc53b11c64d6c2a8826d01d205cc832809b068a0d640a182c114e500c600a80630b06194c38b86770cf20232009cabb002500060008030814f000469d40a58002059a04dc001140d025e0008108812b00040a3408f800202e2046c0011a81022e0008c3e810f000423640858002341a040c001109d01f6000878a80f300041c4407780020882039c00117d101be000948280db00044cf406780025182031c0011a6101860008d4a80bf0004641405d800233d202dc0011ac1013e0008bfc809b000463e404b8002353a024c0011ac5011e0008d98808300046da403f800232a201ec001194d009e0008b348043000458d400b8db60332003d437006d000602080470bca002c4e685bf0ebe0cfc00280270002093c01e80b1030d0006020803f008e17940058021139a16fc3af833f000a001c29f82c1057a00f41c28027000248840378ee51c6e09cc77b8609084a10547768ef3027a3bba023c001007a0fb201fc03d16f1001e01e8b790042001c01e800b0082009c3af853b0f261e5419f800d020e00142a880491c3a011c02589cd00fa0f54327823b007e03544808411113a03441d68597006e10ac79388a302a60612025c681128a049461e877b042d011e2f285f30d0209144a2403d804200f43c98046807b0084020803d139a009402f4043aa4609943f48c00807b00f4010800b008200043af8297020e010c3cd804d061a0d6c19f86cf01361cd4002803702ee464417b815f1aba1a8c025835906da158c79b8d92809b0a5c94c934b006a1b3c0a640438ebe002c0008681020e009c19f8d35274e31d2011c57d19f900860368a570082008433e80f68043010452b800b00da00842a5800701022a24011402180da008c0208a570016008403e853b007e240444e93c9009e00dc1b393d700ce2a7a01fcb650ec5008601086a9044a01b4011804114ae002c0038081007e010c7c5835f1966040c1b3873d125a2a2c54b8b570c6d010e0208a57001601b40038081189100fe0208a57001601b4003808126cd008e03693c9008217940108a5700161d7c0278a5502ee00dc215919300d60204329800b00421aa49bb80270ebe001c29d833f0f2a00145f980dd0309008652b804100da1534086400b807e008c0218023007e0104005868702f9002e0058023007e0104013875f009a016c3548021067e2d5452f86792a460df42a8894480b7008c01f8240809b00fc00080230016001c020804d16aa1b2c52f86792a4653dc59e872f034229f2026c02300b5002e000803f0016008c53e400b808201340058023007e009c3af8241067e00845aa86cb0cf21304a91871d16d65642026c5eb017a031c14e83c2804701040268023007e29648dd93790e6e1cc455291c700d9008e020804d0bd60c0c14b8023007e2a343678a548047008c020405b807e05f2026c00107da00fe0208675251a021401f86a3080a192a01fc04d00822acc9f5803f251a0ebc33a85eb00ba285ca56800712221d94480888b00b62fec1af89dd1989016e02093eb000e2acc01f89110eca241c3d786750bd6017450b823b251a021401386670e060be402d875f0686) (ReplayFast.packedGroup 6 0x96032801700021e5414780030d063844010875503aa02fc99d40218416019404f828f06ae06dc39883290f1e37540f8800d2425005e149828f06ae3844247832902961d54011400986b20a3c14180030002013c00980a70016005c004802106ae1cdc18d803700ea00c401a842b019a45dc04988d7059a06dc4198225251d00863c980210f1e1d5c056808c8043029c2bb801f8baa013402e8015063a10b43a78e0e80131e4c29d879522e615dc004801980ba01fc1da80b2802f004c05380030baa0d64141868b11ae22fc000804f0f260184008d4250041002e00980a7000617541ac82830d461a2c46d887b0002013c3c987950f020d5c39b803700c60184026805d095255ec22f8015076a14ec054400380021e4c00982a9033608dc369802f052e00cc40381070d0230cc4e3833f000a3b8c72082d9041e0e846fd9363218201ec1bf8a848003000c3cd8013014e0004005835906ae0a0c14b829306360ca411b85d50022009446b888d003214e42e680170365006604b88d909b6005200bc111010a135c00c4011813e38442e781b703ee11d411391a51b5d002e001800b0022171c70840118006002c00b81db002200a45bd401989fe017200bc5c109690046001879b001629d40ed8897000204c45e8861907161cc439a809105e60ffc00c82368017000c2a5800100061e6c00980a70016027c70885cf036e07dc663847508e204441d78c031b5e10ac45a8bb123760a0c11b917711ae22fc4468835293a01f2005c00b010a004c05383b500b9002e001801f03ee07e4008800b00021e6c00980a717a218641c5834506361cc439a832906a602d4179869d02ae08dc040801718062df41f1839b012e01dc328880700d1007e008836d000612d40d9811117a22dec1948cc70a86007a012c68b24de0122008c36d0002000c06481f3129e384425a8025011204c42e181290a820042012c0030a8200a40888003096a152c00fc097002600040538077002246ec4ba831b009e1a8c0258775122e20c444588f7066217e4a4e80848023000403b809700061e6c00980a7046e1754008831b11ee245c03091db0095004600980a7046e17540008077012e000c3cd835b0506013c008868b27da235c0238c1f007d0046051823680170db4001879b00261cbc399873706b646ec141828f0526004405d80c9295607cc4a78059096a132c41f84850262002c1d2945280231cdc5e8400b846e029c046808300e202549f688bb010e09ea000c0030f36004c0538011009e002c0da81b703ee0444012836d003e01e40038055006e10ac6d79213008a1cbc39b802b069a1f541ad823727ce0a0c2ea917711ae10a445f86530bfa17fc000808704624fbc3a38026803f000c00581b5004a07e400f402586b20d5c1478737131e01cc01b400b80060264049802300e60094035800a804b02640118093003d008e0038037005a04c200fc003002229d40398727004a012a008c06d0007007c00980a7004608dc008804b0f3a000c085835906ae0a0c14787370e621cd403a803708564f9c2bb928922ee0234469804d28a6246c3a491c4804b0db411b835b0e6e1cc439a8075006e10ac9f3805f216a3f2c17986510119008e14b835900061e72008c02300220a5c1ac800300c1004600f804b0026029c11b80250006004401e842d00b900f60278359050617548bb804d019e01fa012c06100471bdc3ce401f803e1e72009c025022a028401e805b011e004c025823700820234041802300b9010602e8237010a10b40c9804100c247d453b408f80b600f40508025046e045404d808e81470184353804a81370174030804b17860292047c05b007a02840128237022a0066046808300ba176c0258a650032005429c807e80bf0ab41ac405b807a02840128237013615dc3ce806b00e6171c25a81b5012603341478bb106b60d6409887370e62225c17980750856028c04692890095008e216801900464a2201ec33f00be02840588795022a009411b805b11260b1c559808d04d200f202dc05f00b602bc166405b8162016c02f808f0132024c066838107b102be05080b1004a04540408795046e492c02e842d00c224dc031408f8f2a02f4a75837f058e03f417587310f1d017e058805b0f2a045401282370476017c0658081067e0084057804d011a099401c405f8162016c3ca8025046e045402f80bf0102023c057c33f00ba018c2168f0d0af202960c98014811f08ec0468263067e008401c804c80bf08ec05080b10f2a04540128237011e0234131803d867e008401e803900bd023e3ab8317067e00847f980e50cea239a01ec33f000a023404785db015e00e4139881d0079016e050805b075e15dc3ca8025046e0454052805d016710b4030808522762284031887911c902963ca802507c20f343c2810b1b99016e0128237014202dc02d80cb017e0294946808c80b7009411b80b7022a016c05080b30132024c3ca928d011a029406394eb06fe4cec54183f3171902ce05b8025022a016c3ca823701420cfc05940b7822a0172059c42d0276380c513924b09a24a341318ee701e200146fa8271004102c60278025046e045404d8031006a1e143c0877d06b20d5c141828f0e6e0c6c39a80cd00ea024c21593e72a2a06dcab286110222023411283310bb620ba04dc079000e))) (q (ReplayFast.packedGroup 5 0x27fc2c1866326023c540b980068023004c002800d0012002c0108015003e00445518b1c80270014004801300462762009cae3001a2fec0098021801600047068014800b0024011800b002e0084017801500fe001401589d915c62fdc01280390eda010c5ee402b800a0c747c989bf140200ac01c824f0ede010c055830e800b31dc4f48bc50e960d7c96e8c5b1112010c7998895000a533c30f88fb005900860048021005f2fcc6958b1118e60d7c01c8043196500860058021005e007c58e402f802e008c005801500fe00ac016c01f18fd007600e8c7480570094015801f141100ae18e874f0286541441e801f0676093c6a14025803e2ffa010c5830029006600b800900423bf40068023005a080409a8019001e009472c8e490cba0f42012c023005d0086004800d0042008c0058135003200c401589b90cc626cc73c802517d900ae1008e5900563922018c13504020304ac58e48805f26cc04e80c500fd000633d8000805b19fc000402b822e562a013c76b000100964ec811917b6014a011c5590001001e2698007036100863b4800080330a2c00c401d911e230400e4007800e27541ab873700e9007e3c88000803b0b4c41b40198402131c4f54011800215140008017002600443c88bfb002a01fc6a68aa318f5005e2a78000802700042a780010a8a19740088791002634445fb865d00fe00746a140138002194c2a286630f22003c5fa86631a1e198c03f801d1a7900463298d2f0cba198c6958d29001f00043a985e32642101432680e7287500363cb80008017151400040098f320002003c255018e3eba000c00100cd000e1708c548003022c0378007001a002c003809f036e384400080090f0a0e041bf80030d0600ec06681f500a203d46638023018611c2005c0071c22027c0db800900021dfc3c287950026029c00189e7025a049c0958131004610ec069847306a60ebc4ad82250f6a01fa003c00100121e1400087950002000c341804f0f26004c005800f006e01e4003802d0262113424784b50f56300c02b89e6801f029c02e842d00c2018c03f84d7076a239443b88bf111a4d9419784fe8017004c0538003009e14ec02a801f00c615e400a400980020d64004879505060a3c15f800f0022002c01085770f26004c05380030032005a010c577000600040278013014e14ec00f80178062048a008c73106ad002e1ac8283051e0024007800100161e3a007c0010f26004c05380030baa013c006800f002e1e3c351868b11ae018445f8010802f3844079875480130d64149828f00061a0c0008009013e019400b80251c2200842d185a51316052c23880290185) (q (ReplayFast.packedGroup 2 0x2c4400880130006239cac8870d058606d2001d52300060b9c4778df6802734bc1888241159e13f47584011a19e04140db4007800a00340038af5178a31ec011800b002e00044f4801500fe003c96e811d0039001e003801700fd001e0028019001213d4008800d0046002c00089bf140a005400f800f1412) (ReplayFast.packedGroup 1 0x13800b004600040ad802902ba04dc00d80c7003e06349e4400180120064002800d000e008c00b8001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40713 : (runProg 6 (evenMask 217) (s40713,get4 s40713 0) p40713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h77 h84 h90 h91 h96 h100 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s40713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z807 u96 96),(R (R Z4833 u32 32) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1817,(R Z5364 u90 90),Z1817,Z1817⟩,⟨(R (R Z2585 u54 54) u58 58),Z6875,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3691,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z994 u28 28),(R Z4956 u91 91),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1990 7),(R Z5457 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2714 u84 84),Z7292,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u1 Z398 1),Z3859,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1201,(R Z5107 u84 84),Z1201,Z1201⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5612 u32 32) u96 96),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7746 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4450 u32 32) u96 96),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1595,(R (R Z5236 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2406,Z5789,Z2406,Z2406⟩,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3525,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z4870,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5388 u90 90),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2634,Z6900,Z2634,Z2634⟩⟩,⟨⟨(R Z294 u69 69),Z3738,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1070 u69 69),(R (R Z4983 u32 32) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2024,(R Z5502 u91 91),Z2024,Z2024⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7446 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z459,(R (R Z3923 u32 32) u96 96),Z459,Z459⟩,⟨(R u57 Z1244 57),(R Z5146 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2221 108),(R (R Z5628 u32 32) u96 96),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u57 Z2940 57),Z7847,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u30 Z655 30),Z4607,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1695 65),Z5284,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2443,Z5821,Z2443,Z2443⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4899,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1902,(R Z5405 u90 90),Z1902,Z1902⟩,⟨Z2657,(R Z6999 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z327 71),Z3780,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,Z5029,Z1108,Z1108⟩,⟨(R u100 Z2068 100),Z5535,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2847,(R Z7568 u28 28),Z2847,Z2847⟩⟩,⟨⟨Z500,(R (R Z4203 u32 32) u96 96),Z500,Z500⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R Z5171 u84 84),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z5645 u32 32) u96 96),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z713 7),(R Z4758 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1738 u36 36),Z5310,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u108 Z2487 108),Z5861,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3645,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z964 u84 84) u91 91),Z4931,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5422 u91 91),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2677,(R Z7192 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z343 7),Z3822,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5072 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2102 57),Z5580,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2864,(R Z7649 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z546,(R (R Z4370 u32 32) u96 96),Z546,Z546⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2313,Z5750,Z2313,Z2313⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z765,(R Z4793 u90 90),Z765,Z765⟩,⟨Z1758,(R Z5332 u90 90),Z1758,Z1758⟩,⟨(R u57 Z2524 57),Z6762,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3495,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R (R Z4837 u32 32) u96 96),Z811,Z811⟩,⟨(R u100 Z1848 100),(R Z5371 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2602,Z6887,Z2602,Z2602⟩⟩,⟨⟨Z267,Z3707,Z267,Z267⟩,⟨Z1044,(R (R Z4966 u32 32) u96 96),Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R Z5474 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7310 u28 28) u77 77),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z3863,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u32 32),(R (R (R Z5116 u32 32) u84 84) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5616 u32 32) u96 96),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u128 Z2909 128),(R Z7753 u28 28),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4455 u32 32) u96 96),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1603 u96 96),(R (R Z5240 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2413,Z5794,Z2413,Z2413⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3548,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z871,Z4874,Z871,Z871⟩,⟨(R u100 Z1867 100),(R Z5392 u90 90),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2642,(R Z6923 u77 77),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z305 7),Z3754,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,(R (R Z4987 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2044,(R Z5508 u91 91),Z2044,Z2044⟩,⟨Z2828,(R Z7451 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z473,Z4013,Z473,Z473⟩,⟨(R u121 Z1280 121),(R Z5152 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2225 108),(R (R Z5632 u32 32) u96 96),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u30 Z664 30),Z4647,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1703 65),Z5288,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2449,Z5838,Z2449,Z2449⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3608,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4905 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1914,(R Z5409 u90 90),Z1914,Z1914⟩,⟨Z2661,(R Z7072 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z331 71),Z3786,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5037,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u100 Z2073 100),Z5552,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2851,(R Z7589 u28 28),Z2851,Z2851⟩⟩,⟨⟨Z512,(R Z4270 u90 90),Z512,Z512⟩,⟨Z1447,(R Z5177 u84 84),Z1447,Z1447⟩,⟨(R u108 Z2278 108),(R (R Z5649 u32 32) u96 96),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z720 7),(R Z4762 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,(R (R Z5317 u90 90) u91 91),Z1743,Z1743⟩,⟨(R u128 (R u108 Z2497 108) 128),Z5866,(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z969 u91 91),Z4936,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1957,(R Z5429 u91 91),Z1957,Z1957⟩,⟨(R Z2687 u36 36),(R Z7217 u28 28),(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u71 Z363 71),Z3826,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R (R Z5600 u32 32) u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2869,(R Z7694 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z557,(R (R Z4427 u32 32) u96 96),Z557,Z557⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5201 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5759,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R u128 (R u108 Z3114 108) 128)⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4800 u32 32) u91 91) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1787 u36 36),(R Z5337 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2542 121),(R Z6808 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4855,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5378 u90 90),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6891 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z271,Z3713,Z271,Z271⟩,⟨Z1053,Z4971,Z1053,Z1053⟩,⟨(R u71 Z2012 71),(R Z5480 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2745 u61 61),(R (R Z7353 u28 28) u77 77),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z440,Z3875,Z440,Z440⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R (R Z5120 u32 32) u84 84) u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2209,(R (R Z5620 u32 32) u96 96),Z2209,Z2209⟩,⟨(R u128 Z2913 128),(R Z7761 u28 28),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z4463 u32 32) u96 96),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u1 Z1663 1),(R (R Z5244 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2428,Z5800,Z2428,Z2428⟩,(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z879,Z4878,Z879,Z879⟩,⟨Z1888,(R Z5396 u90 90),Z1888,Z1888⟩,⟨Z2646,(R Z6931 u77 77),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z314 7),Z3759,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1081 30),Z5013,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2053 u36 36),(R (R Z5513 u32 32) u96 96),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2832,(R Z7512 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4071 u32 32) u96 96),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5158 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2233,(R (R Z5636 u32 32) u96 96),Z2233,Z2233⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R Z699 u77 77) u94 94),(R Z4736 u91 91),(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨Z1718,Z5292,Z1718,Z1718⟩,⟨Z2453,Z5848,Z2453,Z2453⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,(R Z4918 u84 84),Z932,Z932⟩,⟨(R Z1922 u69 69),(R Z5413 u90 90),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2665,(R Z7128 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z335 7),Z3800,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z5044,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2080,Z5559,Z2080,Z2080⟩,⟨Z2855,(R Z7594 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z520,(R Z4294 u90 90),Z520,Z520⟩,⟨(R Z1473 u61 61),(R Z5183 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5718,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z736 71),Z4775,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1750 100),(R (R Z5321 u90 90) u91 91),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2507,Z5871,Z2507,Z2507⟩,Z3384⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3670,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z976,(R Z4943 u90 90),Z976,Z976⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R Z5435 u32 32) u91 91) u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2693,(R Z7249 u28 28),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z367 71),Z3830,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),(R (R Z5604 u32 32) u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2875,(R Z7735 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z573,(R (R Z4434 u32 32) u96 96),Z573,Z573⟩,⟨Z1566,(R Z5207 u90 90),Z1566,Z1566⟩,⟨(R (R (R Z2345 u77 77) u110 110) u125 125),Z5776,(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R (R Z2345 u77 77) u110 110) u125 125)⟩,Z3231⟩,⟨⟨Z785,Z4819,Z785,Z785⟩,⟨Z1791,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1791,Z1791⟩,⟨(R u121 Z2550 121),(R Z6840 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4862,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1856 100),(R Z5382 u90 90),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2619,Z6895,Z2619,Z2619⟩⟩,⟨⟨Z290,Z3722,Z290,Z290⟩,⟨Z1060,Z4978,Z1060,Z1060⟩,⟨(R u71 Z2019 71),(R Z5490 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2764,(R Z7413 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z453,Z3883,Z453,Z453⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R (R Z5124 u32 32) u84 84) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u108 Z2216 108),(R (R Z5624 u32 32) u96 96),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z2923,Z7770,Z2923,Z2923⟩⟩,⟨⟨Z625,Z4539,Z625,Z625⟩,⟨(R u1 Z1672 1),Z5267,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2438,Z5816,Z2438,Z2438⟩,(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3570,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z887,Z4888,Z887,Z887⟩,⟨Z1897,(R Z5400 u90 90),Z1897,Z1897⟩,⟨Z2651,(R Z6993 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),Z3763,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,Z5018,Z1088,Z1088⟩,⟨Z2059,(R (R Z5517 u32 32) u96 96),Z2059,Z2059⟩,⟨Z2838,(R Z7526 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4139 u32 32) u84 84) u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1364 u28 28),(R Z5165 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2269 108),(R (R Z5640 u32 32) u96 96),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4745,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1732,Z5300,Z1732,Z1732⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5855,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3352⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,⟨Z941,Z4927,Z941,Z941⟩,⟨Z1928,(R Z5417 u90 90),Z1928,Z1928⟩,⟨Z2670,(R Z7135 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z339 7),Z3806,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5066 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),Z5572,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2859,Z7615,Z2859,Z2859⟩⟩,⟨⟨Z541,(R (R (R Z4317 u32 32) u91 91) u96 96),Z541,Z541⟩,⟨(R (R (R Z1497 u77 77) u94 94) u125 125),(R Z5189 u84 84),(R (R (R Z1497 u77 77) u94 94) u125 125),(R (R (R Z1497 u77 77) u94 94) u125 125)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5740,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4786 u32 32) u90 90) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1754 100),(R (R Z5325 u90 90) u91 91),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2516 57),Z6745,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3390⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3675,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z983,(R Z4949 u90 90),Z983,Z983⟩,⟨(R u7 Z1981 7),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u100 Z2698 100),(R Z7255 u28 28),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z386,Z3837,Z386,Z386⟩,⟨Z1182,(R (R Z5095 u84 84) u91 91),Z1182,Z1182⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5608 u32 32) u96 96),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z2884,(R Z7740 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z578,(R (R Z4442 u32 32) u96 96),Z578,Z578⟩,⟨(R Z1577 u32 32),(R (R Z5222 u32 32) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2402,Z5781,Z2402,Z2402⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z799,(R (R Z4829 u32 32) u96 96),Z799,Z799⟩,⟨(R u100 Z1797 100),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2570,(R Z6845 u28 28),Z2570,Z2570⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3475,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z808 u96 96),(R (R Z4834 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1845 100),(R Z5365 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6884,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3692,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z4959 u91 91),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z5462 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2719,(R Z7294 u77 77),Z2719,Z2719⟩⟩,⟨⟨(R u1 Z402 1),Z3860,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1203 u32 32),(R Z5108 u84 84),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2166 108),(R (R Z5613 u32 32) u96 96),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7747 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z583,(R (R Z4451 u32 32) u96 96),Z583,Z583⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5237 u32 32) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2407,Z5790,Z2407,Z2407⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,Z4871,Z859,Z859⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5389 u90 90),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2635,(R Z6901 u77 77),Z2635,Z2635⟩⟩,⟨⟨(R Z295 u69 69),Z3739,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1072 u69 69),(R (R Z4984 u32 32) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2030,(R Z5503 u91 91),Z2030,Z2030⟩,⟨Z2825,(R Z7447 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z461,(R (R Z3997 u32 32) u96 96),Z461,Z461⟩,⟨(R u57 Z1248 57),(R Z5147 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2222 108),(R (R Z5629 u32 32) u96 96),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u57 Z2941 57),Z7852,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z657,Z4619,Z657,Z657⟩,⟨(R u65 Z1698 65),Z5285,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2444,Z5827,Z2444,Z2444⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z913 u84 84),Z4901,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1903,(R Z5406 u90 90),Z1903,Z1903⟩,⟨Z2658,(R Z7043 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z328 71),Z3782,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,Z5031,Z1114,Z1114⟩,⟨(R u100 Z2069 100),Z5544,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2848,(R Z7578 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z503,(R (R (R Z4261 u32 32) u90 90) u96 96),Z503,Z503⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5172 u84 84),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u108 Z2275 108),(R (R Z5646 u32 32) u96 96),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z714 7),(R Z4759 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1739 100),Z5311,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u128 Z2488 128),Z5862,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3647,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),Z4932,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5423 u91 91),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2679,Z7199,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z344 7),Z3823,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),Z5584,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2865,(R Z7650 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z547,(R (R Z4371 u32 32) u96 96),Z547,Z547⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5198 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5752,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z771,(R Z4796 u90 90),Z771,Z771⟩,⟨Z1763,(R Z5333 u90 90),Z1763,Z1763⟩,⟨(R u121 Z2535 121),(R Z6783 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),Z4850,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5374 u90 90),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6888,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨Z268,Z3708,Z268,Z268⟩,⟨Z1046,Z4968,Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R Z5476 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7322 u28 28) u77 77),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z3864,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,(R (R (R Z5117 u32 32) u84 84) u96 96),Z1212,Z1212⟩,⟨Z2189,(R (R Z5617 u32 32) u96 96),Z2189,Z2189⟩,⟨Z2910,(R Z7754 u28 28),Z2910,Z2910⟩⟩,⟨⟨Z589,(R (R Z4458 u32 32) u96 96),Z589,Z589⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5241 u32 32) u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2425,Z5795,Z2425,Z2425⟩,Z3256⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z4875,Z873,Z873⟩,⟨Z1871,(R Z5393 u90 90),Z1871,Z1871⟩,⟨Z2643,(R Z6925 u77 77),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z306 7),Z3756,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,(R (R Z4988 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2045,(R (R Z5510 u32 32) u96 96),Z2045,Z2045⟩,⟨Z2829,(R Z7452 u28 28),Z2829,Z2829⟩⟩,⟨⟨Z477,Z4015,Z477,Z477⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5155 u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2226,(R (R Z5633 u32 32) u96 96),Z2226,Z2226⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u30 Z666 30),Z4671,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1704 65),Z5289,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2450,Z5841,Z2450,Z2450⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3609,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R (R (R Z4908 u32 32) u84 84) u96 96),Z917,Z917⟩,⟨(R Z1919 u69 69),(R Z5410 u90 90),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2662,Z7079,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z332 71),Z3787,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5038,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u100 Z2074 100),Z5553,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2852,(R Z7590 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z514,(R Z4274 u90 90),Z514,Z514⟩,⟨(R u30 Z1449 30),(R Z5178 u84 84),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z5650 u32 32) u96 96),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z722 7),(R Z4766 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,(R (R Z5318 u90 90) u91 91),Z1744,Z1744⟩,⟨(R u108 Z2498 108),Z5867,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3378⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,⟨Z971,(R (R Z4937 u90 90) u91 91),Z971,Z971⟩,⟨Z1963,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1963,Z1963⟩,⟨(R Z2689 u36 36),(R Z7228 u28 28),(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u71 Z364 71),Z3827,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R (R Z5082 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),(R (R Z5601 u32 32) u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2872,(R Z7695 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4430 u32 32) u96 96),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R u30 Z1521 30) u32 32),(R Z5202 u90 90),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨Z2332,Z5761,Z2332,Z2332⟩,(R u128 (R u108 Z3116 108) 128)⟩,⟨⟨Z780,(R Z4803 u91 91),Z780,Z780⟩,⟨(R Z1788 u36 36),(R (R (R Z5341 u32 32) u90 90) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2544 121),Z6811,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4856,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5379 u90 90),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R (R Z2612 u118 118) u122 122),Z6892,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨Z287,Z3715,Z287,Z287⟩,⟨Z1054,Z4972,Z1054,Z1054⟩,⟨(R u71 Z2013 71),(R Z5481 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2757,(R (R Z7354 u28 28) u77 77),Z2757,Z2757⟩⟩,⟨⟨Z443,Z3880,Z443,Z443⟩,⟨(R Z1231 u84 84),(R (R (R Z5121 u32 32) u84 84) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2210 u44 44),(R (R Z5621 u32 32) u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2914,(R Z7762 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z593,(R (R Z4466 u32 32) u96 96),Z593,Z593⟩,⟨(R u1 Z1666 1),(R (R Z5245 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2429,Z5806,Z2429,Z2429⟩,(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,Z4880,Z882,Z882⟩,⟨Z1893,(R Z5397 u90 90),Z1893,Z1893⟩,⟨Z2647,(R Z6936 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z315 7),Z3760,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,Z5015,Z1082,Z1082⟩,⟨(R Z2055 u36 36),(R (R Z5514 u32 32) u96 96),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2834,(R Z7522 u28 28),Z2834,Z2834⟩⟩,⟨⟨Z488,(R (R Z4131 u84 84) u91 91),Z488,Z488⟩,⟨Z1353,(R Z5162 u84 84),Z1353,Z1353⟩,⟨Z2234,(R (R Z5637 u32 32) u96 96),Z2234,Z2234⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R (R Z4738 u32 32) u96 96),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨Z1720,Z5293,Z1720,Z1720⟩,⟨Z2454,Z5849,Z2454,Z2454⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,(R Z4919 u84 84),Z935,Z935⟩,⟨(R Z1923 u69 69),(R Z5414 u90 90),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2666,(R Z7130 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z336 7),Z3801,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z5054,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z5561,Z2083,Z2083⟩,⟨Z2856,(R Z7595 u28 28),Z2856,Z2856⟩⟩,⟨⟨Z523,(R Z4298 u90 90),Z523,Z523⟩,⟨Z1484,(R Z5184 u84 84),Z1484,Z1484⟩,⟨(R u108 Z2284 108),Z5723,(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z739 71),Z4779,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1751 100),(R (R Z5322 u90 90) u91 91),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2509 57),Z5872,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3385⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3671,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z977,(R Z4944 u90 90),Z977,Z977⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R Z5436 u32 32) u91 91) u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2694,(R Z7250 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z368 71),Z3831,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R (R Z5087 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R (R Z5605 u32 32) u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2876,(R Z7736 u28 28),Z2876,Z2876⟩⟩,⟨⟨Z574,(R (R Z4435 u32 32) u96 96),Z574,Z574⟩,⟨Z1571,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1571,Z1571⟩,⟨(R (R (R Z2346 u77 77) u110 110) u125 125),Z5777,(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R (R Z2346 u77 77) u110 110) u125 125)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z788,Z4821,Z788,Z788⟩,⟨(R u100 Z1793 100),(R (R (R Z5345 u32 32) u90 90) u96 96),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2551 121),(R Z6841 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z4865,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5383 u90 90),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2620,Z6896,Z2620,Z2620⟩⟩,⟨⟨Z291,Z3733,Z291,Z291⟩,⟨Z1062,(R (R Z4980 u32 32) u96 96),Z1062,Z1062⟩,⟨(R u71 Z2021 71),(R Z5491 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7434 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z454,Z3884,Z454,Z454⟩,⟨Z1235,(R (R (R Z5125 u32 32) u84 84) u96 96),Z1235,Z1235⟩,⟨(R u108 Z2217 108),(R (R Z5625 u32 32) u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u128 Z2924 128),Z7830,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z652,Z4551,Z652,Z652⟩,⟨(R u65 Z1689 65),Z5276,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2439,Z5817,Z2439,Z2439⟩,(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,Z4889,Z897,Z897⟩,⟨Z1898,(R Z5401 u90 90),Z1898,Z1898⟩,⟨Z2652,(R Z6995 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),Z3775,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1090 30),Z5021,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u100 Z2061 100),(R (R Z5518 u32 32) u96 96),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2840,(R Z7528 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R Z492 u90 90),(R Z4179 u84 84),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R Z1365 u28 28),(R Z5167 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R Z5641 u32 32) u96 96),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3018⟩,⟨⟨Z705,Z4747,Z705,Z705⟩,⟨(R Z1734 u36 36),Z5301,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5856,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3641,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,Z4928,Z942,Z942⟩,⟨Z1931,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1931,Z1931⟩,⟨Z2671,Z7158,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z340 7),Z3808,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R Z5067 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),Z5574,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2860,Z7630,Z2860,Z2860⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R (R Z1498 u77 77) u94 94) u125 125),(R Z5190 u84 84),(R (R (R Z1498 u77 77) u94 94) u125 125),(R (R (R Z1498 u77 77) u94 94) u125 125)⟩,⟨(R u108 Z2291 108),Z5741,(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z751 71),(R Z4788 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,(R (R Z5326 u90 90) u91 91),Z1755,Z1755⟩,⟨(R u57 Z2518 57),Z6751,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3412⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3677,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z986,(R Z4950 u90 90),Z986,Z986⟩,⟨(R u7 Z1984 7),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u100 Z2700 100),(R Z7256 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z387,Z3840,Z387,Z387⟩,⟨Z1183,(R (R Z5100 u84 84) u91 91),Z1183,Z1183⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5609 u32 32) u96 96),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z2885,(R Z7742 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4443 u32 32) u96 96),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1578 u32 32),Z5228,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2403,Z5782,Z2403,Z2403⟩,(R u128 Z3242 128)⟩,⟨⟨Z802,(R (R Z4830 u32 32) u96 96),Z802,Z802⟩,⟨(R u100 Z1799 100),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2576,(R Z6846 u28 28),Z2576,Z2576⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z809 u96 96),(R (R Z4835 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5366 u90 90),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2590,(R Z6885 u77 77),Z2590,Z2590⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3694,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R Z4962 u91 91),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R Z5466 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2732,(R Z7295 u77 77),Z2732,Z2732⟩⟩,⟨⟨(R u65 Z415 65),Z3861,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1205,(R Z5110 u84 84),Z1205,Z1205⟩,⟨Z2171,(R (R Z5614 u32 32) u96 96),Z2171,Z2171⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7751 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z4453 u32 32) u96 96),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5238 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2408,Z5791,Z2408,Z2408⟩,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3546,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,Z4872,Z864,Z864⟩,⟨(R u100 Z1863 100),(R Z5390 u90 90),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2637,(R Z6920 u77 77),Z2637,Z2637⟩⟩,⟨⟨(R Z296 u69 69),Z3750,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1074 u69 69),(R (R Z4985 u32 32) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2032,(R Z5504 u91 91),Z2032,Z2032⟩,⟨Z2826,(R Z7448 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z462,(R (R Z3998 u32 32) u96 96),Z462,Z462⟩,⟨(R u57 Z1250 57),(R Z5148 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2223 108),(R (R Z5630 u32 32) u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u30 Z658 30),Z4630,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1700 65),Z5286,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2446,Z5835,Z2446,Z2446⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3598,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4902,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1905,(R Z5407 u90 90),Z1905,Z1905⟩,⟨Z2659,Z7050,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z329 71),Z3783,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1123 u94 94),Z5032,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2070,Z5548,Z2070,Z2070⟩,⟨Z2849,Z7581,Z2849,Z2849⟩⟩,⟨⟨Z506,(R (R (R Z4262 u32 32) u90 90) u96 96),Z506,Z506⟩,⟨(R (R (R Z1445 u84 84) u91 91) u96 96),(R Z5173 u84 84),(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z5647 u32 32) u96 96),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z716 7),(R Z4760 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1740 100),(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2489,Z5864,Z2489,Z2489⟩,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3649,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),Z4934,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1951,(R Z5424 u91 91),Z1951,Z1951⟩,⟨Z2681,Z7201,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z361 71),Z3824,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R (R Z5598 u32 32) u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2866,(R Z7688 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z548,(R (R Z4425 u32 32) u96 96),Z548,Z548⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5199 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5753,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z773,(R Z4797 u90 90),Z773,Z773⟩,⟨Z1765,(R Z5334 u90 90),Z1765,Z1765⟩,⟨(R u121 Z2538 121),Z6790,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3500,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),Z4853,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1850 100),(R Z5375 u90 90),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6889,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨Z269,Z3710,Z269,Z269⟩,⟨Z1049,Z4969,Z1049,Z1049⟩,⟨(R u71 Z2007 71),(R Z5478 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7338 u77 77),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z3866,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1224,(R (R (R Z5118 u32 32) u84 84) u96 96),Z1224,Z1224⟩,⟨Z2204,(R (R Z5618 u32 32) u96 96),Z2204,Z2204⟩,⟨Z2911,(R Z7756 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4459 u32 32) u96 96),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R Z1605 u91 91),(R (R Z5242 u32 32) u96 96),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2426,Z5796,Z2426,Z2426⟩,Z3257⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3551,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z4876,Z875,Z875⟩,⟨Z1879,(R Z5394 u90 90),Z1879,Z1879⟩,⟨Z2644,(R Z6926 u77 77),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z309 7),Z3757,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u30 Z1078 30),(R (R Z4989 u32 32) u96 96),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2050,(R (R Z5511 u32 32) u96 96),Z2050,Z2050⟩,⟨Z2830,(R Z7491 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z479,Z4065,Z479,Z479⟩,⟨(R u30 Z1294 30),(R Z5156 u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2230,(R (R Z5634 u32 32) u96 96),Z2230,Z2230⟩,(R u121 Z2955 121)⟩,⟨⟨(R u30 Z669 30),Z4714,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1706,Z5290,Z1706,Z1706⟩,⟨Z2451,Z5842,Z2451,Z2451⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3610,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,(R Z4911 u84 84),Z924,Z924⟩,⟨(R Z1920 u69 69),(R Z5411 u90 90),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2663,(R Z7097 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3789,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5040,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u100 Z2075 100),Z5556,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2853,(R Z7591 u28 28),Z2853,Z2853⟩⟩,⟨⟨Z515,(R Z4282 u90 90),Z515,Z515⟩,⟨(R u30 Z1455 30),(R Z5180 u84 84),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u108 Z2281 108),(R (R Z5651 u32 32) u96 96),(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z723 7),(R Z4768 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,(R (R Z5319 u90 90) u91 91),Z1746,Z1746⟩,⟨(R u128 (R u108 Z2499 108) 128),Z5868,(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,Z3380⟩⟩,⟨⟨⟨Z158,Z3665,Z158,Z158⟩,⟨Z973,(R (R (R Z4939 u32 32) u90 90) u96 96),Z973,Z973⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R (R Z5433 u32 32) u91 91) u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2691 u36 36),(R Z7238 u28 28),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u71 Z365 71),Z3828,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),(R (R Z5602 u32 32) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2873,(R Z7733 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4431 u32 32) u96 96),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1553,(R Z5203 u90 90),Z1553,Z1553⟩,⟨(R (R Z2342 u110 110) u125 125),Z5766,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R u108 Z3117 108)⟩,⟨⟨(R Z782 u32 32),(R Z4807 u91 91),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1789 u36 36),(R (R (R Z5342 u32 32) u90 90) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2547 121),(R Z6829 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3506,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z4857,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1854 100),(R Z5380 u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2613,Z6893,Z2613,Z2613⟩⟩,⟨⟨Z288,Z3716,Z288,Z288⟩,⟨Z1056,Z4974,Z1056,Z1056⟩,⟨(R u71 Z2016 71),(R Z5486 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2758,(R (R Z7359 u28 28) u77 77),Z2758,Z2758⟩⟩,⟨⟨Z447,Z3881,Z447,Z447⟩,⟨(R Z1232 u96 96),(R (R (R Z5122 u32 32) u84 84) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2212 u44 44),(R (R Z5622 u32 32) u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u128 Z2921 128),(R Z7766 u28 28),(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z620,(R (R Z4467 u32 32) u96 96),Z620,Z620⟩,⟨(R u1 Z1668 1),(R (R Z5246 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2431,Z5814,Z2431,Z2431⟩,(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3568,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z4881,Z883,Z883⟩,⟨Z1894,(R Z5398 u90 90),Z1894,Z1894⟩,⟨Z2648,(R Z6961 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z316 7),Z3761,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 Z1084 30),Z5016,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2056 u36 36),(R (R Z5515 u32 32) u96 96),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2836,(R Z7524 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R Z489 u90 90),(R (R (R Z4137 u32 32) u84 84) u96 96),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1358,(R Z5163 u84 84),Z1358,Z1358⟩,⟨Z2235,(R (R Z5638 u32 32) u96 96),Z2235,Z2235⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z4740,(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨Z1729,Z5296,Z1729,Z1729⟩,⟨Z2463,Z5852,Z2463,Z2463⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z938,(R Z4920 u84 84),Z938,Z938⟩,⟨Z1924,(R Z5415 u90 90),Z1924,Z1924⟩,⟨Z2667,(R Z7132 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z337 7),Z3803,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z5059 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),Z5566,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2857,(R Z7596 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z532,(R Z4310 u90 90),Z532,Z532⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5185 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5736,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z740 71),Z4783,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1752 100),(R (R Z5323 u90 90) u91 91),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2512 57),Z6713,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3386⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3672,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z980,(R Z4946 u90 90),Z980,Z980⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R (R Z5437 u32 32) u91 91) u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u100 Z2695 100),(R Z7252 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z369 71),Z3833,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5089 u32 32) u84 84) u91 91) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R (R Z5606 u32 32) u96 96),Z2136,Z2136⟩,⟨Z2877,(R Z7738 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4438 u32 32) u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1572,(R Z5215 u91 91),Z1572,Z1572⟩,⟨(R (R Z2347 u77 77) u125 125),Z5778,(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z795,(R (R Z4827 u32 32) u96 96),Z795,Z795⟩,⟨(R u100 Z1794 100),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2556,(R Z6842 u28 28),Z2556,Z2556⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z4868,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5385 u90 90),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2623,Z6898,Z2623,Z2623⟩⟩,⟨⟨Z292,Z3735,Z292,Z292⟩,⟨Z1064,(R (R Z4981 u32 32) u96 96),Z1064,Z1064⟩,⟨(R u71 Z2022 71),(R Z5492 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7444 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z456,Z3885,Z456,Z456⟩,⟨(R u57 Z1239 57),(R (R (R Z5126 u32 32) u84 84) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2219 108),(R (R Z5626 u32 32) u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2927 u118 118),Z7831,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z653,Z4587,Z653,Z653⟩,⟨(R u65 Z1692 65),Z5277,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2440,Z5818,Z2440,Z2440⟩,(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,Z4890,Z909,Z909⟩,⟨Z1899,(R Z5402 u90 90),Z1899,Z1899⟩,⟨Z2655,(R Z6996 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),Z3776,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,Z5022,Z1103,Z1103⟩,⟨(R u100 Z2062 100),(R (R Z5519 u32 32) u96 96),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2843,(R Z7529 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z493,(R (R Z4201 u32 32) u96 96),Z493,Z493⟩,⟨(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R Z5168 u84 84),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96)⟩,⟨(R u108 Z2271 108),(R (R Z5642 u32 32) u96 96),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z707 7),Z4748,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1735 u36 36),Z5304,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u108 Z2485 108),Z5859,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3642,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z4929,Z943,Z943⟩,⟨Z1937,(R Z5420 u91 91),Z1937,Z1937⟩,⟨Z2673,(R Z7175 u77 77),Z2673,Z2673⟩⟩,⟨⟨(R u7 Z341 7),Z3818,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R Z5070 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),Z5576,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2862,Z7631,Z2862,Z2862⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4319 u32 32) u91 91) u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1499 u77 77) u125 125),(R Z5191 u84 84),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨Z2295,Z5744,Z2295,Z2295⟩,(R Z3069 u91 91)⟩,⟨⟨(R Z754 u77 77),(R Z4791 u90 90),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1756,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1756,Z1756⟩,⟨(R u57 Z2521 57),(R Z6754 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3413⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3689,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z989,(R Z4951 u90 90),Z989,Z989⟩,⟨(R u7 Z1986 7),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u100 Z2704 100),Z7284,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u1 Z389 1),Z3854,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1189,(R (R (R Z5102 u32 32) u84 84) u96 96),Z1189,Z1189⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5610 u32 32) u96 96),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z2888,(R Z7743 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z580,(R (R Z4446 u32 32) u96 96),Z580,Z580⟩,⟨Z1579,Z5229,Z1579,Z1579⟩,⟨Z2404,Z5786,Z2404,Z2404⟩,(R u128 Z3243 128)⟩,⟨⟨(R Z805 u96 96),(R (R Z4831 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1805,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1805,Z1805⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6847 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z810 u96 96),(R (R Z4836 u32 32) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u100 Z1847 100),(R Z5370 u90 90),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2596,Z6886,Z2596,Z2596⟩⟩,⟨⟨Z247,Z3696,Z247,Z247⟩,⟨Z1034,(R Z4964 u91 91),Z1034,Z1034⟩,⟨(R u7 Z1995 7),(R Z5468 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2735,(R (R Z7297 u28 28) u77 77),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z421 65),Z3862,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1206 u32 32),(R Z5112 u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u108 Z2177 108),(R (R Z5615 u32 32) u96 96),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7752 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4454 u32 32) u96 96),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5239 u32 32) u96 96),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2411,Z5793,Z2411,Z2411⟩,Z3254⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z4873,Z868,Z868⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5391 u90 90),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2640,(R (R Z6922 u28 28) u77 77),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z304 7),Z3753,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1075 u69 69),(R (R Z4986 u32 32) u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2038,(R Z5506 u91 91),Z2038,Z2038⟩,⟨Z2827,(R Z7450 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z467,(R (R Z3999 u32 32) u96 96),Z467,Z467⟩,⟨(R u121 Z1279 121),(R Z5149 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2224 108),(R (R Z5631 u32 32) u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u57 Z2946 57)⟩,⟨⟨Z663,Z4635,Z663,Z663⟩,⟨(R u65 Z1701 65),Z5287,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2448,Z5837,Z2448,Z2448⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3603,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z915 u90 90),(R Z4904 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1908,(R Z5408 u90 90),Z1908,Z1908⟩,⟨Z2660,(R (R Z7058 u28 28) u77 77),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z330 71),Z3784,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5033,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2072,Z5549,Z2072,Z2072⟩,⟨Z2850,(R Z7588 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z509,(R (R (R Z4263 u32 32) u90 90) u96 96),Z509,Z509⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5176 u84 84),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z5648 u32 32) u96 96),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z719 7),(R Z4761 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1741 100),(R (R Z5316 u90 90) u91 91),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u128 Z2490 128),Z5865,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3651,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),Z4935,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1954,(R Z5425 u91 91),Z1954,Z1954⟩,⟨Z2684,(R Z7205 u28 28),Z2684,Z2684⟩⟩,⟨⟨(R u71 Z362 71),Z3825,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R (R Z5599 u32 32) u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2868,(R Z7691 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z551,(R (R Z4426 u32 32) u96 96),Z551,Z551⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5200 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5754,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z776,(R Z4798 u90 90),Z776,Z776⟩,⟨Z1782,(R Z5335 u90 90),Z1782,Z1782⟩,⟨(R u121 Z2541 121),(R Z6796 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z4854,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1851 100),(R Z5376 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2610 u122 122),Z6890,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z270,Z3712,Z270,Z270⟩,⟨Z1051,Z4970,Z1051,Z1051⟩,⟨(R u71 Z2010 71),(R Z5479 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7340 u77 77),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z436 u77 77),Z3868,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5119 u32 32) u84 84) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2207,(R (R Z5619 u32 32) u96 96),Z2207,Z2207⟩,⟨(R u128 Z2912 128),(R Z7760 u28 28),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4462 u32 32) u96 96),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1659,(R (R Z5243 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2427,Z5797,Z2427,Z2427⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨Z35,Z3563,Z35,Z35⟩,⟨Z877,Z4877,Z877,Z877⟩,⟨Z1885,(R Z5395 u90 90),Z1885,Z1885⟩,⟨Z2645,(R Z6929 u77 77),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z312 7),Z3758,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1079,(R (R Z4990 u32 32) u96 96),Z1079,Z1079⟩,⟨(R Z2052 u36 36),(R (R Z5512 u32 32) u96 96),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2831,Z7494,Z2831,Z2831⟩⟩,⟨⟨Z484,(R (R Z4070 u32 32) u96 96),Z484,Z484⟩,⟨(R u30 Z1305 30),(R Z5157 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2232,(R (R Z5635 u32 32) u96 96),Z2232,Z2232⟩,(R u121 Z2956 121)⟩,⟨⟨Z689,Z4727,Z689,Z689⟩,⟨Z1712,Z5291,Z1712,Z1712⟩,⟨Z2452,Z5845,Z2452,Z2452⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3611,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R Z4914 u84 84),Z926,Z926⟩,⟨(R Z1921 u69 69),(R Z5412 u90 90),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2664,(R Z7118 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z334,Z3799,Z334,Z334⟩,⟨Z1129,Z5041,Z1129,Z1129⟩,⟨Z2076,Z5557,Z2076,Z2076⟩,⟨Z2854,(R Z7592 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z519,(R Z4286 u90 90),Z519,Z519⟩,⟨Z1461,(R Z5181 u84 84),Z1461,Z1461⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z5652 u32 32) u96 96),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z725 7),(R (R Z4771 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1749 100),(R (R Z5320 u90 90) u91 91),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u128 Z2500 128),Z5869,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3382⟩⟩,⟨⟨⟨Z162,Z3666,Z162,Z162⟩,⟨Z974,(R Z4942 u90 90),Z974,Z974⟩,⟨(R Z1973 u118 118),(R (R (R Z5434 u32 32) u91 91) u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2692 u36 36),(R Z7248 u28 28),(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u71 Z366 71),Z3829,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R (R Z5085 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),(R (R Z5603 u32 32) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2874,(R Z7734 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4433 u32 32) u96 96),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1564,(R Z5206 u90 90),Z1564,Z1564⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),Z5774,(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,Z3211⟩,⟨⟨(R Z783 u32 32),(R (R Z4813 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1790 u36 36),(R (R (R Z5343 u32 32) u90 90) u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2548 121),(R Z6839 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3515,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z4860,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5381 u90 90),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2616,Z6894,Z2616,Z2616⟩⟩,⟨⟨Z289,Z3719,Z289,Z289⟩,⟨Z1058,Z4976,Z1058,Z1058⟩,⟨(R u71 Z2018 71),(R Z5488 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2761,(R Z7401 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z452,Z3882,Z452,Z452⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5123 u32 32) u84 84) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2214 u44 44),(R (R Z5623 u32 32) u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u128 Z2922 128),(R Z7768 u28 28),(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z621,Z4523,Z621,Z621⟩,⟨(R u1 Z1669 1),Z5260,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2433,Z5815,Z2433,Z2433⟩,(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3569,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z884,Z4882,Z884,Z884⟩,⟨Z1895,(R Z5399 u90 90),Z1895,Z1895⟩,⟨Z2649,(R Z6992 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z317 7),Z3762,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 Z1087 30),Z5017,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u100 Z2057 100),(R (R Z5516 u32 32) u96 96),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2837,(R Z7525 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4138 u32 32) u84 84) u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1363 u28 28),(R Z5164 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2241,(R (R Z5639 u32 32) u96 96),Z2241,Z2241⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),Z4743,(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1731,Z5297,Z1731,Z1731⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5854,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3351⟩⟩,⟨⟨⟨Z87,Z3633,Z87,Z87⟩,⟨Z940,(R (R Z4924 u32 32) u96 96),Z940,Z940⟩,⟨Z1925,(R Z5416 u90 90),Z1925,Z1925⟩,⟨Z2668,(R Z7134 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z338 7),Z3805,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z5568,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2858,Z7603,Z2858,Z2858⟩⟩,⟨⟨(R Z540 u91 91),(R Z4311 u90 90),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1496 u77 77) u94 94) u125 125),(R Z5186 u84 84),(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R (R Z1496 u77 77) u94 94) u125 125)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5738,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z748 71),(R (R Z4784 u90 90) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1753 100),(R (R Z5324 u90 90) u91 91),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2515 57),(R Z6738 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3388⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3674,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z982,(R Z4947 u90 90),Z982,Z982⟩,⟨Z1977,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1977,Z1977⟩,⟨Z2697,(R Z7254 u28 28),Z2697,Z2697⟩⟩,⟨⟨(R u71 Z370 71),Z3835,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R (R Z5092 u84 84) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,(R (R Z5607 u32 32) u96 96),Z2145,Z2145⟩,⟨Z2878,(R Z7739 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z577,(R (R Z4439 u32 32) u96 96),Z577,Z577⟩,⟨(R Z1574 u32 32),(R Z5221 u91 91),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2401,Z5780,Z2401,Z2401⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z797,(R (R Z4828 u32 32) u96 96),Z797,Z797⟩,⟨(R u100 Z1796 100),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2560,(R Z6843 u28 28),Z2560,Z2560⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z4869,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1860 100),(R Z5387 u90 90),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2632,Z6899,Z2632,Z2632⟩⟩,⟨⟨Z293,Z3737,Z293,Z293⟩,⟨Z1067,(R (R Z4982 u32 32) u96 96),Z1067,Z1067⟩,⟨(R u71 Z2023 71),(R Z5495 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7445 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z458,(R Z3903 u84 84),Z458,Z458⟩,⟨(R u57 Z1242 57),(R Z5143 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2220 108),(R (R Z5627 u32 32) u96 96),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u57 Z2939 57),Z7841,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z654,Z4606,Z654,Z654⟩,⟨(R u65 Z1694 65),Z5278,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2441,Z5819,Z2441,Z2441⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4894,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1900,(R Z5404 u90 90),Z1900,Z1900⟩,⟨Z2656,(R Z6998 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z322 71),Z3778,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,Z5025,Z1105,Z1105⟩,⟨(R u100 Z2067 100),(R (R Z5520 u32 32) u96 96),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2846,(R Z7530 u28 28),Z2846,Z2846⟩⟩,⟨⟨Z499,(R (R Z4202 u32 32) u96 96),Z499,Z499⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R Z5170 u84 84),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96)⟩,⟨(R u108 Z2272 108),(R (R Z5644 u32 32) u96 96),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4755 u32 32) u84 84) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1736 u36 36),Z5309,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u128 (R u108 Z2486 108) 128),Z5860,(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3644,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z956,Z4930,Z956,Z956⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5421 u91 91),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2675,Z7189,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z342 7),Z3821,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5071 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),Z5578,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2863,(R Z7643 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4369 u32 32) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5193 u90 90) u91 91),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2310,Z5745,Z2310,Z2310⟩,Z3071⟩,⟨⟨Z758,(R Z4792 u90 90),Z758,Z758⟩,⟨Z1757,(R Z5331 u90 90),Z1757,Z1757⟩,⟨(R u57 Z2522 57),Z6761,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3690,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z992 u28 28),(R (R (R Z4953 u32 32) u91 91) u96 96),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1987 7),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u100 Z2706 100),Z7286,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u1 Z392 1),Z3858,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1195,(R Z5106 u84 84),Z1195,Z1195⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5611 u32 32) u96 96),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2897,(R Z7745 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4447 u32 32) u96 96),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1594,Z5230,Z1594,Z1594⟩,⟨Z2405,Z5788,Z2405,Z2405⟩,(R u128 Z3244 128)⟩,⟨⟨Z806,(R (R Z4832 u32 32) u96 96),Z806,Z806⟩,⟨Z1808,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1808,Z1808⟩,⟨(R (R Z2582 u54 54) u58 58),Z6867,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3471⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40713 ok40713)
