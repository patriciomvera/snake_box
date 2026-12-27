import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s21771 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981902375839809622) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 6272640657369000624136) (lf 127005875364007) (lf 127005875364007)) (lf 14564270217) (lf 16175177957)) (node (node (lf 1663115) (lf 9150359765465805717532) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 828750301761896460) (lf 12819226795) (lf 12819226795)) (lf 14698586323) (lf 761917)) (node (node (lf 46731190542357) (lf 9150503900445091135552) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711688377) (lf 8191048005539336503318) (lf 16711688377) (lf 16711688377)) (lf 1794139) (lf 3440941)) (node (node (lf 120956816408716) (lf 972854493581082636) (lf 120956816408716) (lf 120956816408716)) (node (lf 15235342531) (lf 6494019616045590200356) (lf 15235342531) (lf 15235342531)) (lf 6778560549) (lf 3219847))) (node (node (node (lf 1204359) (lf 1080990363735162982) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 882806691161735176) (lf 1400875) (lf 1400875)) (lf 13758980293) (lf 1974385)) (node (node (lf 253969) (lf 9150539909450900865052) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 8191246158425383026700) (lf 864788446912544912) (lf 864788446912544912)) (lf 120960776315090) (lf 3350935)) (node (node (lf 963870385950048390) (lf 8855419050058031251528) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575931) (lf 7969786155846221561878) (lf 4362575931) (lf 4362575931)) (lf 6241755165) (lf 3547567)) (node (node (lf 14966595743) (lf 8190984947447971807240) (lf 14966595743) (lf 14966595743)) (node (lf 125908377215173) (lf 972878685722574886) (lf 125908377215173) (lf 125908377215173)) (lf 127008828350631) (lf 900805696441352220))) (node (node (node (lf 4630814725) (lf 11543085080) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 8191327221019652587528) (lf 26941055082509) (lf 26941055082509)) (lf 7449731147) (lf 1859795)) (node (node (lf 1695879) (lf 117659287601196) (lf 1695879) (lf 1695879)) (node (lf 12416606373) (lf 972862187813158932) (lf 12416606373) (lf 12416606373)) (lf 122609976533143) (lf 3293455)) (node (node (lf 32437539397651) (lf 9150666036628746534988) (lf 32437539397651) (lf 32437539397651)) (node (lf 7084410014100092207262) (lf 7305631313796454940698) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 14967070935) (lf 3293515)) (node (node (lf 12953329823) (lf 6051207670890045292552) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821732469624815622) (lf 891817192172601406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8121098341) (lf 981884783653765174))) (node (node (node (lf 4899151881) (lf 954875276826345496) (lf 4899151881) (lf 4899151881)) (node (lf 1433647) (lf 5682272791614206427148) (lf 1433647) (lf 1433647)) (lf 1695945) (lf 16577650871)) (node (node (lf 10805715081) (lf 131953610063926) (lf 10805715081) (lf 10805715081)) (node (lf 101717107859607) (lf 855780690384781332) (lf 101717107859607) (lf 101717107859607)) (lf 66526426865689) (lf 3195163)) (node (node (lf 8043492070650799079562) (lf 125358956118106) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197695665) (lf 7969885237237047148570) (lf 141300197695665) (lf 141300197695665)) (lf 2105561) (lf 3277151)) (node (node (lf 15235080355) (lf 7305604282303086018568) (lf 15235080355) (lf 15235080355)) (lf 5973286983) (lf 130857723248842) (lf 1035937874518523976)))) (node (node (node (node (lf 286731) (lf 14362402902) (lf 286731) (lf 286731)) (node (lf 1035927981531652230) (lf 7305658325498614562824) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 99739700883462732043010058) (lf 15906676909)) (node (node (lf 80999653353768227677749252) (lf 9150422815860589019164) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 7010501415318493364236) (lf 16040583343) (lf 16040583343)) (lf 14430134467) (lf 1941725)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 828750302432985110) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 122610245066907) (lf 3408183)) (node (node (lf 2214846487) (lf 855780694075883568) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 7969849213937586257956) (lf 46734412161093) (lf 46734412161093)) (lf 129757741859012) (lf 3473789))) (node (node (node (lf 1335435) (lf 15435874315) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 7305766411889671651336) (lf 102816082665643) (lf 102816082665643)) (lf 112713566560397) (lf 141303419363505)) (node (node (lf 647199) (lf 131951865233436) (lf 647199) (lf 647199)) (node (lf 1080969475564880016) (lf 747680004065902612) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 1761367) (lf 3211529)) (node (node (lf 13745439023113) (lf 9150611991234194735176) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575901) (lf 999900282413105174) (lf 4362575901) (lf 4362575901)) (lf 14832853149) (lf 3260741)) (node (node (lf 12819095703) (lf 738665108095533064) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 7453340380972290916390) (lf 125907840311429) (lf 125907840311429)) (lf 135805189808295) (lf 1080949681536499740))) (node (node (node (lf 11074117765) (lf 954868679756480536) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 738667307118788620) (lf 97318390292645) (lf 97318390292645)) (lf 1695947) (lf 991349)) (node (node (lf 7600842271574581133446) (lf 136350985551916) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1507492) (lf 792721498568917012) (lf 1507492) (lf 1507492)) (lf 9076770979996205891734) (lf 3227925)) (node (node (lf 85232590957989897477251082) (lf 8486529211176512684116) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144030826654) (lf 828752501724708890) (lf 864796144030826654) (lf 864796144030826654)) (lf 14967038111) (lf 3391829)) (node (node (lf 12953329809) (lf 828744803935240200) (lf 12953329809) (lf 12953329809)) (node (lf 127007486189767) (lf 1071965575314260038) (lf 127007486189767) (lf 127007486189767)) (lf 827465) (lf 12214919222))) (node (node (node (lf 900799099506311300) (lf 1026937269984591896) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 7969669056758351577100) (lf 7449485359) (lf 7449485359)) (lf 13758963857) (lf 141303956299961)) (node (node (lf 1319057) (lf 105565599039546) (lf 1319057) (lf 1319057)) (node (lf 105015642742935) (lf 118759604551700) (lf 105015642742935) (lf 105015642742935)) (lf 12691900403601361141784) (lf 3440925)) (node (node (lf 1286173) (lf 8855473108646722584676) (lf 1286173) (lf 1286173)) (node (lf 1153027620231053472) (lf 7010510433512864399392) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1153043565163249824) (lf 3260783)) (node (node (lf 6778363941) (lf 6125039683181291503624) (lf 6778363941) (lf 6778363941)) (lf 48933166948361) (lf 130857051963562) (lf 13422878792)))) (node (node (node (node (lf 548899) (lf 14630871130) (lf 548899) (lf 548899)) (node (lf 319525) (lf 7305676339897124077576) (lf 319525) (lf 319525)) (lf 13758980291) (lf 1648378493358686254)) (node (node (lf 95118293049477) (lf 7527172387765978988572) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703085) (lf 7969741114352389636108) (lf 7583703085) (lf 7583703085)) (lf 1744981) (lf 17249018049)) (node (node (lf 84023517438318590189256710) (lf 131954281152576) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911276699) (lf 6125057705276382412822) (lf 105015911276699) (lf 105015911276699)) (lf 999920078253867162) (lf 3522875)) (node (node (lf 4228112411) (lf 5682227753418909384712) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 7453250308979743342630) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 129757741613220) (lf 85771235328007))) (node (node (node (lf 1597603) (lf 16107266160) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 7305793433487435923464) (lf 11745452195) (lf 11745452195)) (lf 14832738445) (lf 1153054011731837104)) (node (node (lf 1302673) (lf 7822284272944942678060) (lf 1302673) (lf 1302673)) (node (lf 1532083) (lf 855766396733407252) (lf 1532083) (lf 1532083)) (lf 52232641372183) (lf 3178765)) (node (node (lf 48929945346057) (lf 126457259802696) (lf 48929945346057) (lf 48929945346057)) (node (lf 96111964126363120197550110) (lf 7305793441184017317910) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 14832804045) (lf 3227975)) (node (node (lf 1318945) (lf 855758700151996424) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 7010555475006696325162) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1108012517094375590) (lf 837764098019508268))) (node (node (node (lf 188423) (lf 918844280247222296) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 101164465160204) (lf 130304007577765) (lf 130304007577765)) (lf 13893198023) (lf 8121147447)) (node (node (lf 3288473613) (lf 109963377180726) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 972865486348091412) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 48934106603593) (lf 3211543)) (node (node (lf 102814874558611) (lf 9150666041026793046100) (lf 102814874558611) (lf 102814874558611)) (node (lf 1441187619047702576) (lf 7305658335394219212826) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 17248805081) (lf 3539285)) (node (node (lf 2885984291) (lf 7453160220494521352200) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 7969885260326791331908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 991305) (lf 12483354682))) (node (node (node (lf 1138699) (lf 1117010363385823256) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 6493947545257412608012) (lf 4228243495) (lf 4228243495)) (lf 1646737) (lf 140754200477880)) (node (node (lf 1812111379) (lf 117660227125306) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 891820483057057812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14564384969) (lf 3277089)) (node (node (lf 18143888187405) (lf 131956697071716) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 891813892027105312) (lf 5033730115) (lf 5033730115)) (lf 15369789635) (lf 3359091)) (node (node (lf 11611185285) (lf 7231844327605877866504) (lf 11611185285) (lf 11611185285)) (lf 119310502125765) (lf 7584194605) (lf 1026932874555457612)))) (node (node (node (node (lf 1204357) (lf 1117018060974129252) (lf 1204357) (lf 1204357)) (node (lf 3288637449) (lf 7010555456314998652936) (lf 3288637449) (lf 3288637449)) (lf 8043708269824413548682) (lf 132507192058031)) (node (node (lf 7526974222789667537028) (lf 8486403079600620503068) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132504104607919) (lf 7010555458514021908492) (lf 132504104607919) (lf 132504104607919)) (lf 102762974708232082422267924) (lf 3187075)) (node (node (lf 118209782145171) (lf 8412670170690432434248) (lf 118209782145171) (lf 118209782145171)) (node (lf 104466155454618) (lf 828753600967917590) (lf 104466155454618) (lf 104466155454618)) (lf 6241869901) (lf 3408193)) (node (node (lf 6375858207) (lf 6493884492663606050824) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 855785095410728998) (lf 117111747289283) (lf 117111747289283)) (lf 6912794663) (lf 125353386082328))) (node (node (node (lf 4630585349) (lf 1035913683047514136) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 7453376393276635529224) (lf 1417261) (lf 1417261)) (lf 8707854107422429315212) (lf 111830139851395718072385586)) (node (node (lf 1433739) (lf 9150503889449974857772) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 747682203089190932) (lf 12282388643) (lf 12282388643)) (lf 135804250415303) (lf 3162383)) (node (node (lf 48930482233353) (lf 9150539935839179931724) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691372719) (lf 6125039693076896153626) (lf 106115691372719) (lf 106115691372719)) (lf 12913148743045081579550) (lf 3162443)) (node (node (lf 10625612834976808796184) (lf 972852292208459784) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1630279) (lf 7305793455477668479024) (lf 1630279) (lf 1630279)) (lf 843877) (lf 837769595577647158))) (node (node (node (lf 1237127) (lf 1035937872303685656) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907620) (lf 909804095509004300) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 16040714439) (lf 16712130775)) (node (node (lf 9731940489) (lf 8855464076158700388406) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 101166210138132) (lf 101717107957927) (lf 101717107957927)) (lf 48934106505241) (lf 3326231)) (node (node (lf 120407194820755) (lf 125358687682646) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691389089) (lf 828759098794573850) (lf 106115691389089) (lf 106115691389089)) (lf 17248805025) (lf 3277145)) (node (node (lf 12013838499) (lf 6125012661583527231496) (lf 12013838499) (lf 12013838499)) (lf 1646665) (lf 16040878283) (lf 12886007872))) (node (node (node (lf 614411) (lf 15435874328) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 7969687071156861091852) (lf 11879702695) (lf 11879702695)) (lf 5839167571) (lf 1007707)) (node (node (lf 14161207443) (lf 136351925076026) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 5903651740395191353366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16711885013) (lf 3162411)) (node (node (lf 121506840682637) (lf 136354877866086) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161584323) (lf 6272640672762163413028) (lf 14161584323) (lf 14161584323)) (lf 15504007331) (lf 3424633)) (node (node (lf 1026915284114751620) (lf 6272631650169745866760) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 119310502125705) (lf 1974509) (lf 1117009264881107028))))) (node (node (node (node (node (lf 548869) (lf 1035945571099918422) (lf 548869) (lf 548869)) (node (lf 819750800901554310) (lf 6494001586253917896712) (lf 819750800901554310) (lf 819750800901554310)) (lf 972888033719779464) (lf 16175177933)) (node (node (lf 1155085) (lf 7379517370382741323804) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 7010483400919983849484) (lf 16040452267) (lf 16040452267)) (lf 14295916739) (lf 14020074998952721350716)) (node (node (lf 10182728842672787832836) (lf 7896161332227578953792) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136352328261814) (lf 6051252714582900473878) (lf 136352328261814) (lf 136352328261814)) (lf 52232909840411) (lf 3457325)) (node (node (lf 120957017759884) (lf 96765278027796) (lf 120957017759884) (lf 120957017759884)) (node (lf 14161633475) (lf 7010528450110397169700) (lf 14161633475) (lf 14161633475)) (lf 107598678076771388835266596) (lf 3375485))) (node (node (node (lf 1335431) (lf 1117019160485757030) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 891813890416492552) (lf 32438747504683) (lf 32438747504683)) (lf 13758980237) (lf 7584210993)) (node (node (lf 385041) (lf 116558702215196) (lf 385041) (lf 385041)) (node (lf 1080969475564880044) (lf 693636807732150292) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 118761551708356) (lf 3514795)) (node (node (lf 963870386419851398) (lf 119860189937736) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094124077) (lf 855785094336987158) (lf 4094124077) (lf 4094124077)) (lf 1810651) (lf 3178821)) (node (node (lf 10671579287) (lf 675614712372822024) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 999900283486847014) (lf 117111478853765) (lf 117111478853765)) (lf 135805726941383) (lf 954848891969896476))) (node (node (node (lf 9463472261) (lf 12214255640) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651620) (lf 675616911396077580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6375989319) (lf 1859763)) (node (node (lf 1433759) (lf 9150611975841031946284) (lf 1433759) (lf 1433759)) (node (lf 12349489316) (lf 738678302235164692) (lf 12349489316) (lf 12349489316)) (lf 9076798002144061571270) (lf 3326223)) (node (node (lf 50031738724379) (lf 136353133035596) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299327662) (lf 7969714100451206758426) (lf 864796144299327662) (lf 864796144299327662)) (lf 14967070927) (lf 3342667)) (node (node (lf 106113677893777) (lf 6124994647185017716744) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217821735768226848774) (lf 972881985465417790) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7584129097) (lf 1026920779927552054))) (node (node (node (lf 79791760533807327459983364) (lf 1026932871938015256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 6124994649384040972300) (lf 3288719403) (lf 3288719403)) (lf 16174932169) (lf 1117028512710705334)) (node (node (lf 11879456905) (lf 136351656640566) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669479) (lf 891809487940616212) (lf 135802102669479) (lf 135802102669479)) (lf 66526426767385) (lf 3244315)) (node (node (lf 8043618172539944263818) (lf 126458467762266) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197695649) (lf 6125057710773940551712) (lf 141300197695649) (lf 141300197695649)) (lf 1777825) (lf 3318163)) (node (node (lf 12013887651) (lf 7453178234893030866952) (lf 12013887651) (lf 12013887651)) (lf 48933166964745) (lf 130857723248810) (lf 1035937874786959432)))) (node (node (node (node (lf 548875) (lf 14362001419) (lf 548875) (lf 548875)) (node (lf 8486322024707295297670) (lf 7969741112153366380552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12175202411205714526218) (lf 15906480301)) (node (node (lf 81000833945388945089052676) (lf 102265050841116) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 6272640659568023879692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14430134419) (lf 17181802716)) (node (node (lf 30238650343447) (lf 125357211287616) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178124558541550665754) (lf 7010483406417541988374) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 122610245001371) (lf 3424567)) (node (node (lf 4228128799) (lf 104465953628222) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 6494019617145101828134) (lf 55530505183301) (lf 55530505183301)) (lf 129757741858980) (lf 3506557))) (node (node (node (lf 1597579) (lf 15436177510) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 7453340364479616499720) (lf 11745468587) (lf 11745468587)) (lf 14832738501) (lf 16175194289)) (node (node (lf 81605370723245044590002182) (lf 136349911810076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080969475564863632) (lf 765694402843820052) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 52232775721031) (lf 3227913)) (node (node (lf 48929945346069) (lf 125357748158536) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094009373) (lf 7305766419586253045782) (lf 4094009373) (lf 4094009373)) (lf 1810645) (lf 3342661)) (node (node (lf 14966579351) (lf 747672307484491784) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 7969849215037097885734) (lf 125908377182341) (lf 125908377182341)) (lf 1108016365720846534) (lf 1080949681804935196))) (node (node (node (lf 13221601413) (lf 963875879145439256) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 747674506507747340) (lf 97318390292621) (lf 97318390292621)) (lf 1695943) (lf 958565)) (node (node (lf 1187857) (lf 7379562420672666271798) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 101165807435796) (lf 1499191) (lf 1499191)) (lf 9076798002144061472918) (lf 3277077)) (node (node (lf 85232590957989897410068490) (lf 8855464092651374805076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 6272640667264605274138) (lf 860289795624386718) (lf 860289795624386718)) (lf 1004422578034032798) (lf 3424597)) (node (node (lf 864779649745649808) (lf 7010438362724686807048) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127008023060679) (lf 7305793463174249873470) (lf 127008023060679) (lf 127008023060679)) (lf 8121098313) (lf 12214951990))) (node (node (node (lf 109960357789828) (lf 1117009263874179096) (lf 109960357789828) (lf 109960357789828)) (node (lf 3154468903) (lf 6051225687487578062860) (lf 3154468903) (lf 3154468903)) (lf 1974477) (lf 136905775325369)) (node (node (lf 1450129) (lf 8855337977568157040698) (lf 1450129) (lf 1450129)) (node (lf 135802505322663) (lf 122058139484180) (lf 135802505322663) (lf 135802505322663)) (lf 14564384981) (lf 3178785)) (node (node (lf 18143888236565) (lf 9150621013826612281444) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027619828400288) (lf 7305658338692754096160) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1859683) (lf 3285391)) (node (node (lf 11611185315) (lf 6493974564656153624584) (lf 11611185315) (lf 11611185315)) (lf 4899512329) (lf 1941613) (lf 13422911560)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035953267949748324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653833) (lf 7453250292487068925960) (lf 3288653833) (lf 3288653833)) (lf 14698520779) (lf 16175194343)) (node (node (lf 112711552835717) (lf 7822320292945868685340) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446957) (lf 6494019602851450667020) (lf 62126769446957) (lf 62126769446957)) (lf 48933972254741) (lf 2105585)) (node (node (lf 84023517546404981246148614) (lf 136352327729216) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911211163) (lf 7010501420816051503126) (lf 105015911211163) (lf 105015911211163)) (lf 999920078253801626) (lf 3309887)) (node (node (lf 6375596059) (lf 5903588682303826657288) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115941660810297348) (lf 8191120071929467584550) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1892455) (lf 85770966892568))) (node (node (node (lf 7158066364012550996100) (lf 16644104312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 7453367386077380771848) (lf 12550791339) (lf 12550791339)) (lf 15906480269) (lf 1007735)) (node (node (lf 1433745) (lf 9150449846254446313516) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 891795194289242132) (lf 1466531) (lf 1466531)) (lf 103367511432038939215151126) (lf 3195149)) (node (node (lf 18143619751945) (lf 9150666034429723279432) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691405495) (lf 7969876227838769135638) (lf 106115691405495) (lf 106115691405495)) (lf 14832803997) (lf 3260743)) (node (node (lf 35736342732825) (lf 882780298318872584) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412670170696942895236) (lf 855785096081817648) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1108016365720617126) (lf 900814492534374444))) (node (node (node (lf 319495) (lf 954873077803057176) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 855760899175251980) (lf 130304007577741) (lf 130304007577741)) (lf 14966972619) (lf 7986798647)) (node (node (lf 2214731785) (lf 116560447045686) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578646) (lf 855774093314916372) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 66526426882133) (lf 3227927)) (node (node (lf 120407060603027) (lf 131955623329876) (lf 120407060603027) (lf 120407060603027)) (node (lf 1441187619047702560) (lf 7453232287984164061210) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 14967054497) (lf 3359063)) (node (node (lf 2886000675) (lf 7969669054559328321544) (lf 2886000675) (lf 2886000675)) (node (lf 8486466154191170060422) (lf 8191246189211708604484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040960227) (lf 12483387450))) (node (node (node (lf 106507) (lf 1035953265466703896) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 828747003226963980) (lf 7449468967) (lf 7449468967)) (lf 1974417) (lf 1153058410315055288)) (node (node (lf 1812127763) (lf 125356808634426) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 972885277557686292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16711885015) (lf 3227943)) (node (node (lf 85837127663781805736280084) (lf 136354743648356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5033746499) (lf 972878685319921696) (lf 5033746499) (lf 5033746499)) (lf 15369789603) (lf 3252619)) (node (node (lf 15369347237) (lf 7305631303900850290696) (lf 15369347237) (lf 15369347237)) (lf 110514274869385) (lf 7315693645) (lf 1080976070084001868)))) (node (node (node (node (lf 1335429) (lf 1117018061242564708) (lf 1335429) (lf 1335429)) (node (lf 401445) (lf 7305703361494888349704) (lf 401445) (lf 401445)) (lf 1679437) (lf 16040911055)) (node (node (lf 7527046280383705464964) (lf 8855337961075482624028) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607917) (lf 7969849200743446724620) (lf 132504104607917) (lf 132504104607917)) (lf 119311307530437) (lf 3227907)) (node (node (lf 118209782210711) (lf 9150539933640156676168) (lf 118209782210711) (lf 118209782210711)) (node (lf 104466155389082) (lf 7010510428015306260502) (lf 104466155389082) (lf 104466155389082)) (lf 6241869853) (lf 3440961)) (node (node (lf 10805829787) (lf 7305541231908302716936) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311491) (lf 882806693175001126) (lf 125907840311491) (lf 125907840311491)) (lf 61029808136231) (lf 136348502523928))) (node (node (node (lf 1409392645) (lf 10469212184) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 7969885227341442498568) (lf 26941055131685) (lf 26941055131685)) (lf 1695823) (lf 2023651)) (node (node (lf 1695883) (lf 8855392013067104190508) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 765696601867108372) (lf 12282388627) (lf 12282388627)) (lf 119311441649815) (lf 3211535)) (node (node (lf 10330573015638421454868) (lf 9150548943038434689100) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691372703) (lf 6272613645666841002010) (lf 106115691372703) (lf 106115691372703)) (lf 1576312102422429726) (lf 3195211)) (node (node (lf 10625612834976808763408) (lf 999873890375335944) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 56630687899719) (lf 7969876242132420296752) (lf 56630687899719) (lf 56630687899719)) (lf 925799) (lf 900819990092513334))) (node (node (node (lf 1368199) (lf 1080973869248479256) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 972854491231715340) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 16040845519) (lf 16712130743)) (node (node (lf 10805715085) (lf 125356540198966) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091751) (lf 855775192826560532) (lf 105015777091751) (lf 105015777091751)) (lf 66526426882073) (lf 3490073)) (node (node (lf 120409073901723) (lf 126458199326806) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197744825) (lf 7969849208440028119066) (lf 141300197744825) (lf 141300197744825)) (lf 1810649) (lf 3162463)) (node (node (lf 15235063971) (lf 6272586614173472079880) (lf 15235063971) (lf 15235063971)) (lf 48933166964805) (lf 16040878251) (lf 954873077803057159))) (node (node (node (lf 1155211) (lf 16107044888) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 6051252709085342334988) (lf 12819243183) (lf 12819243183)) (lf 6107603027) (lf 1007675)) (node (node (lf 12013756563) (lf 7822320312737077985344) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 6125012669280108625942) (lf 12953526455) (lf 12953526455)) (lf 136903762026697) (lf 3195179)) (node (node (lf 87971467575436) (lf 136355548954736) (lf 87971467575436) (lf 87971467575436)) (node (lf 15235326147) (lf 6494001601647080685604) (lf 15235326147) (lf 15235326147)) (lf 1859779) (lf 3449251)) (node (node (lf 6912663591) (lf 6493992579054663139336) (lf 6912663591) (lf 6912663591)) (lf 14564270277) (lf 1941733) (lf 14228185172))))) (node (node (node (node (node (lf 155655) (lf 1080981567373705302) (lf 155655) (lf 155655)) (node (lf 1035923583015338118) (lf 828753600028393480) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1663051) (lf 16175177901)) (node (node (lf 24740957921293) (lf 100066027552796) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226791) (lf 7305631306099873546252) (lf 12819226791) (lf 12819226791)) (lf 14295916691) (lf 2105581)) (node (node (lf 83418980732527781374738436) (lf 8855392024062220468288) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 6125039690877872898070) (lf 1531963) (lf 1531963)) (lf 122610379350219) (lf 3522861)) (node (node (lf 1302559) (lf 765696606900404250) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 7010555471708161441828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 125909316706469) (lf 3391869))) (node (node (node (lf 1597575) (lf 1117019160754192486) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 972878683709308936) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 121509793849541) (lf 16175194349)) (node (node (lf 647185) (lf 117658213859356) (lf 647185) (lf 647185)) (node (lf 1080961229026328720) (lf 720658405899026452) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 120960574963908) (lf 3383707)) (node (node (lf 7896026205551422750854) (lf 8486529204579442917448) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094124061) (lf 891813891356016662) (lf 4094124061) (lf 4094124061)) (lf 14832853205) (lf 3195205)) (node (node (lf 12819095707) (lf 693629111150739464) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 1071957877524906022) (lf 125907571875973) (lf 125907571875973)) (lf 135805726941351) (lf 963856091224653852))) (node (node (node (lf 11074084997) (lf 12482723864) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651596) (lf 693631310173995020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 7449731143) (lf 1728691)) (node (node (lf 1695903) (lf 9150666019036560490540) (lf 1695903) (lf 1695903)) (node (lf 1507506) (lf 747685501624123412) (lf 1507506) (lf 1507506)) (lf 8191327264458147414166) (lf 3178773)) (node (node (lf 85231410240267290920763402) (lf 9150548947436481200212) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299327646) (lf 6272631660065350516762) (lf 864796144299327646) (lf 864796144299327646)) (lf 14967070879) (lf 3490125)) (node (node (lf 10805813393) (lf 6272568599774962565128) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 972885284000301124) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 925797) (lf 1080963975456096310))) (node (node (node (lf 79174032212100) (lf 13690830872) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719399) (lf 6272568601973985820684) (lf 3288719399) (lf 3288719399)) (lf 1974479) (lf 2039929)) (node (node (lf 1187977) (lf 7379562422871689527354) (lf 1187977) (lf 1187977)) (node (lf 135802102669463) (lf 972874282441244692) (lf 135802102669463) (lf 135802102669463)) (lf 12691760790363645214744) (lf 3277083)) (node (node (lf 8043618171440365453450) (lf 131956025983066) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231119024) (lf 6494001599448057430048) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 17248755873) (lf 3514795)) (node (node (lf 15235113123) (lf 8191047997842755108872) (lf 15235113123) (lf 15235113123)) (lf 4899528713) (lf 130857723052202) (lf 1080973870792310856)))) (node (node (node (node (lf 286739) (lf 14362435670) (lf 286739) (lf 286739)) (node (lf 3288653861) (lf 6494019600652427411464) (lf 3288653861) (lf 3288653861)) (lf 12175256455500754599946) (lf 1957999)) (node (node (lf 95118293082253) (lf 9150449837458353291292) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 6494001588452941152268) (lf 1450033) (lf 1450033)) (lf 14698569923) (lf 17249018097)) (node (node (lf 47832447000599) (lf 126456722931776) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178115550791936065562) (lf 7231844335302459260950) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 120410684874907) (lf 3359035)) (node (node (lf 6375612447) (lf 630578715964833800) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 828755801064947750) (lf 55531042054213) (lf 55531042054213)) (lf 125909249589412) (lf 3539325))) (node (node (node (lf 1335443) (lf 1117024658043895920) (lf 1335443) (lf 1335443)) (node (lf 11611234467) (lf 7969849198544423469064) (lf 11611234467) (lf 11611234467)) (lf 15906480325) (lf 16175177905)) (node (node (lf 1187979) (lf 100067101294636) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 792716001010696212) (lf 3959873587) (lf 3959873587)) (lf 52232775720983) (lf 3260681)) (node (node (lf 18143619768329) (lf 8855473093253559795784) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 7969849206241004863510) (lf 1564735) (lf 1564735)) (lf 1810637) (lf 3162439)) (node (node (lf 14966841503) (lf 792708304429285384) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 8191210143922015158310) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1108016365720846502) (lf 1116978478555529244))) (node (node (node (lf 13221798021) (lf 1080969471201902616) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 765688905285664780) (lf 95119232770189) (lf 95119232770189)) (lf 1827023) (lf 958549)) (node (node (lf 1140957193) (lf 8855301946572114755638) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 855771894291628052) (lf 34638307581975) (lf 34638307581975)) (lf 9076798001593970114710) (lf 3326229)) (node (node (lf 102815008792731) (lf 9150611997831264501844) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581121) (lf 828753601236353050) (lf 1581121) (lf 1581121)) (lf 1827037) (lf 3473749)) (node (node (lf 1335331) (lf 7231799291609604079624) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 7969876249829001691198) (lf 127008023044291) (lf 127008023044291)) (lf 991345) (lf 981886982677020730))) (node (node (node (lf 109960827576454) (lf 14227767320) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228243499) (lf 6125012663782550487052) (lf 4228243499) (lf 4228243499)) (lf 1679505) (lf 141303956054201)) (node (node (lf 1204243) (lf 109963645616186) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 882809985133166612) (lf 135801968320663) (lf 135801968320663)) (lf 119311441764553) (lf 3211553)) (node (node (lf 18143888236557) (lf 126459138850916) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 7010555469509138186272) (lf 1597507) (lf 1597507)) (lf 15504023779) (lf 3309935)) (node (node (lf 125905692565667) (lf 828750301493461000) (lf 125905692565667) (lf 125905692565667)) (lf 5973286921) (lf 7584194661) (lf 954875280517398604)))) (node (node (node (node (lf 1106053) (lf 1080989263955099748) (lf 1106053) (lf 1106053)) (node (lf 401447) (lf 8191120055436793167880) (lf 401447) (lf 401447)) (lf 14698537163) (lf 16175194319)) (node (node (lf 112711552966797) (lf 7896107269240841109532) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583834161) (lf 7010528436916257636364) (lf 7583834161) (lf 7583834161)) (lf 102762974726248130400632900) (lf 17248952513)) (node (node (lf 84023517546408279848181766) (lf 7822338331533634011208) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 102816351084699) (lf 6272640665065582018582) (lf 102816351084699) (lf 102816351084699)) (lf 990912328639266970) (lf 3350935)) (node (node (lf 4228112407) (lf 6124949611188743929864) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853827) (lf 828759099599880230) (lf 117111478853827) (lf 117111478853827)) (lf 7449927751) (lf 116557292929048))) (node (node (node (lf 872488965) (lf 16644137080) (lf 872488965) (lf 872488965)) (node (lf 12550758563) (lf 7969876220142187741192) (lf 12550758563) (lf 12550758563)) (lf 121509793800333) (lf 974899)) (node (node (lf 1695889) (lf 105564659515436) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 972859988789870612) (lf 1466515) (lf 1466515)) (lf 119311441748167) (lf 3244301)) (node (node (lf 48930482233365) (lf 131954818023496) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691405487) (lf 8191246163922941165590) (lf 106115691405487) (lf 106115691405487)) (lf 14832738461) (lf 3293511)) (node (node (lf 87045020344130017658339344) (lf 891787497707831304) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412670172895966150788) (lf 891813893100847152) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7584145509) (lf 1116987274648551468))) (node (node (node (lf 581639) (lf 963880277192015896) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 882782497342128140) (lf 130303739076749) (lf 130303739076749)) (lf 16040714443) (lf 7986667575)) (node (node (lf 3288473609) (lf 117659958689846) (lf 3288473609) (lf 3288473609)) (node (lf 11437512780695877238806) (lf 765703198936973332) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 48934106603545) (lf 3277079)) (node (node (lf 120409073885339) (lf 136353669906516) (lf 120409073885339) (lf 120409073885339)) (node (lf 1441187618913386528) (lf 8191102050933888303130) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 2105567) (lf 3178841)) (node (node (lf 11208532131) (lf 8191029983444245594120) (lf 11208532131) (lf 11208532131)) (lf 8486466157489772093574) (lf 16040960203) (lf 963875882433953856))) (node (node (node (lf 221195) (lf 1080989262411497496) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 7010456379322219577356) (lf 7449600047) (lf 7449600047)) (lf 1080977173958426768) (lf 136905708208312)) (node (node (lf 10403111059) (lf 126456320278586) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 972886377069330452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 136903762043081) (lf 3260711)) (node (node (lf 88521223397517) (lf 9150666050922397696102) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 7231979448788838760480) (lf 13356277955) (lf 13356277955)) (lf 1892579) (lf 3375481)) (node (node (lf 125905692565637) (lf 7969714090555602108424) (lf 125905692565637) (lf 125905692565637)) (lf 14564270279) (lf 7315693613) (lf 963886877550231636)))) (node (node (node (node (lf 1597573) (lf 15301959780) (lf 1597573) (lf 1597573)) (node (lf 303113) (lf 7969786148149640167432) (lf 303113) (lf 303113)) (lf 42336231399437) (lf 16040911023)) (node (node (lf 7527046286980976582794) (lf 109961632350236) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132503030833297) (lf 7305793435686459179020) (lf 132503030833297) (lf 132503030833297)) (lf 121510599237829) (lf 3260675)) (node (node (lf 819742003734659206) (lf 116561655005256) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 102816283967642) (lf 7305658333195195957270) (lf 102816283967642) (lf 102816283967642)) (lf 6241820749) (lf 3473729)) (node (node (lf 10805829783) (lf 7453115184498247565320) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 891813892429758502) (lf 125908377182403) (lf 125908377182403)) (lf 131407143526599) (lf 1105944))) (node (node (node (lf 2483200005) (lf 864785690750451736) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 8191246156226359771144) (lf 26941055131661) (lf 26941055131661)) (lf 5302214727) (lf 2023635)) (node (node (lf 1302663) (lf 116559775957036) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 101165404733460) (lf 12550824099) (lf 12550824099)) (lf 122609976631495) (lf 3244303)) (node (node (lf 10330573011789929414664) (lf 8855419052257054507084) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911309487) (lf 828750302701420570) (lf 105015911309487) (lf 105015911309487)) (lf 1576312102153994270) (lf 3244363)) (node (node (lf 10625612834976674545680) (lf 5682272789415183171592) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 98530627489893313900199942) (lf 7969885249331675054128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 991335) (lf 918834388870463542))) (node (node (node (lf 1630343) (lf 1117002666804314136) (lf 1630343) (lf 1630343)) (node (lf 1062944631225090188) (lf 999876089398591500) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 13893214409) (lf 16577781975)) (node (node (lf 11879456909) (lf 8855473083357955145782) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 972868784883023892) (lf 105015777091735) (lf 105015777091735)) (lf 66526426865737) (lf 3522841)) (node (node (lf 120409073868947) (lf 131955757547606) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691323553) (lf 8191210137324945391642) (lf 106115691323553) (lf 106115691323553)) (lf 14832836769) (lf 3211615)) (node (node (lf 11476983971) (lf 6493947543058389352456) (lf 11476983971) (lf 11476983971)) (lf 4899528773) (lf 16040681643) (lf 963880280480464968))) (node (node (node (lf 1269899) (lf 16643981336) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 6125039685380314759180) (lf 16040468655) (lf 16040468655)) (lf 5704933443) (lf 1007725)) (node (node (lf 14161240211) (lf 7896107289032050409536) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 828747003898052630) (lf 16711622839) (lf 16711622839)) (lf 16711885001) (lf 3244331)) (node (node (lf 120957017759898) (lf 792710508485935116) (lf 120957017759898) (lf 120957017759898)) (node (lf 13624729795) (lf 828753601907441700) (lf 13624729795) (lf 13624729795)) (lf 1859747) (lf 3506553)) (node (node (lf 88859811120685952352403462) (lf 828752500516749320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 13490495625) (lf 1941709) (lf 14228217940))))) (node (node (node (node (node (lf 155659) (lf 1117010364392734806) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 7010510420318724866056) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 50033081294923) (lf 15906676941)) (node (node (lf 42334217805837) (lf 7379535384781250838556) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 7969714092754625363980) (lf 16040452263) (lf 16040452263)) (lf 14698602707) (lf 2105565)) (node (node (lf 10182981044251920580612) (lf 116561118134336) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576050203) (lf 6493974572352735019030) (lf 34638576050203) (lf 34638576050203)) (lf 121510733373595) (lf 3359031)) (node (node (lf 2214846491) (lf 792723702625468452) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 855785095276511268) (lf 1613893) (lf 1613893)) (lf 130307497435301) (lf 3416479))) (node (node (node (lf 1204363) (lf 15436144742) (lf 1204363) (lf 1204363)) (node (lf 10994466657705893576714) (lf 7231979435594699227144) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 130305886871749) (lf 17248952559)) (node (node (lf 385031) (lf 125354795368476) (lf 385031) (lf 385031)) (node (lf 8855301943827497320592) (lf 738672804676943892) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120960776315076) (lf 3178761)) (node (node (lf 18143619768341) (lf 8855464086054305038408) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362575917) (lf 972878684648833046) (lf 4362575917) (lf 4362575917)) (lf 14832853197) (lf 3227973)) (node (node (lf 14966579355) (lf 720650709317615624) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 7305766428382346068006) (lf 117111747289221) (lf 117111747289221)) (lf 131407143297191) (lf 1026906486276390940))) (node (node (node (lf 13221568645) (lf 900825483422728216) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307602444) (lf 720652908340871180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 7449862223) (lf 135255098540210)) (node (node (lf 1695919) (lf 131952938975276) (lf 1695919) (lf 1695919)) (node (lf 1458340) (lf 765699900402040852) (lf 1458340) (lf 1458340)) (lf 9076798002144061571222) (lf 3195157)) (node (node (lf 85232590831888008332066826) (lf 117661971955796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144299262110) (lf 6493992588950267789338) (lf 864796144299262110) (lf 864796144299262110)) (lf 14967038159) (lf 3375445)) (node (node (lf 12953329821) (lf 6493929528659879837704) (lf 12953329821) (lf 12953329821)) (node (lf 127007083520195) (lf 972886383511928902) (lf 127007083520195) (lf 127007083520195)) (lf 991333) (lf 1116992772206690358))) (node (node (node (lf 900799099506311300) (lf 963886874261880856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 7305586270103599759372) (lf 4228259887) (lf 4228259887)) (lf 1679561) (lf 1693419988264583256)) (node (node (lf 11879587985) (lf 9150449853951027707962) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841255) (lf 104465953177620) (lf 105015642841255) (lf 105015642841255)) (lf 103972048106303450790821912) (lf 3293467)) (node (node (lf 8043618172539877081226) (lf 136354072559706) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1153027620231119008) (lf 828753601639006240) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 2105505) (lf 3539301)) (node (node (lf 1351717) (lf 6051252706886319079432) (lf 1351717) (lf 1351717)) (lf 5973286981) (lf 129757540335786) (lf 1117002667811340360)))) (node (node (node (node (lf 548883) (lf 1026940571136852058) (lf 548883) (lf 548883)) (node (lf 2617548809) (lf 7010528434717234380808) (lf 2617548809) (lf 2617548809)) (lf 13893214411) (lf 13503521126143398363182)) (node (node (lf 112711552868493) (lf 105563585773596) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477613) (lf 828753600296828940) (lf 4362477613) (lf 4362477613)) (lf 14698569875) (lf 2105593)) (node (node (lf 84022336846697872777953286) (lf 9150666030031676768320) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 7969714098252183502870) (lf 105015911276715) (lf 105015911276715)) (lf 999920078253867210) (lf 3391803)) (node (node (lf 2080595991) (lf 5534653800828964536328) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 7010528451209908797478) (lf 55531042086981) (lf 55531042086981)) (lf 1062975421309026468) (lf 3383707))) (node (node (node (lf 1597587) (lf 1117024658312331376) (lf 1597587) (lf 1597587)) (node (lf 12550774955) (lf 8191210127429340741640) (lf 12550774955) (lf 12550774955)) (lf 13758931085) (lf 17248952497)) (node (node (lf 1187975) (lf 102266124582956) (lf 1187975) (lf 1187975)) (node (lf 1499315) (lf 101165136265236) (lf 1499315) (lf 1499315)) (lf 48934106488855) (lf 3326217)) (node (node (lf 48930482233367) (lf 9150620998433449492552) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356244535) (lf 8191210135125922136086) (lf 35738356244535) (lf 35738356244535)) (lf 1810589) (lf 3211591)) (node (node (lf 8191210140627843104918) (lf 101164196724744) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 7969885243834116915238) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1071983720075411622) (lf 10470121500))) (node (node (node (lf 73735) (lf 12885426200) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 792710503452540940) (lf 97318390243469) (lf 97318390243469)) (lf 1958095) (lf 8121147479)) (node (node (lf 2214731789) (lf 8855337975369133785142) (lf 2214731789) (lf 2214731789)) (node (lf 11437260579116744491030) (lf 882793492458504212) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1777753) (lf 3162391)) (node (node (lf 120407194837147) (lf 126458065109076) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356162593) (lf 7010510430214329516058) (lf 35738356162593) (lf 35738356162593)) (lf 1827033) (lf 3490133)) (node (node (lf 2617548835) (lf 7305586267904576503816) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 7969885257028256448574) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 925769) (lf 1080966174479351866))) (node (node (node (lf 109960827576452) (lf 1080981565829988376) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468971) (lf 6272586616372495335436) (lf 7449468971) (lf 7449468971)) (lf 1974473) (lf 140754200477912)) (node (node (lf 1543675923) (lf 116560715481146) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 972881979022753812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 136903762043093) (lf 3244321)) (node (node (lf 15944730714125) (lf 9150666049822886068324) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 855785095008075808) (lf 4765294659) (lf 4765294659)) (lf 1876195) (lf 3482023)) (node (node (lf 15369281699) (lf 7010483398720960593928) (lf 15369281699) (lf 15369281699)) (lf 13490512069) (lf 7584194637) (lf 981896878281670732)))) (node (node (node (node (lf 1138821) (lf 1080989264223535204) (lf 1138821) (lf 1138821)) (node (lf 319497) (lf 828759097586614280) (lf 319497) (lf 319497)) (lf 14698504387) (lf 16175194287)) (node (node (lf 6346382602072256233604) (lf 8412616103305648078876) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132503030849709) (lf 7231889365801174908940) (lf 132503030849709) (lf 132503030849709)) (lf 102762974726248130400632852) (lf 2105537)) (node (node (lf 84023517546408279781031942) (lf 112163608428616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155454634) (lf 6494001593950499291158) (lf 104466155454634) (lf 104466155454634)) (lf 6241869909) (lf 3375425)) (node (node (lf 6375596055) (lf 6272523563778688778248) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 7010555472807673069606) (lf 125907571876035) (lf 125907571876035)) (lf 7449927719) (lf 117656804573208))) (node (node (node (lf 1409359877) (lf 900805692213133336) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 8191237149027105013768) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 130305886822541) (lf 1007715)) (node (node (lf 1302667) (lf 109962706092076) (lf 1302667) (lf 1302667)) (node (lf 12550856883) (lf 738675003700232212) (lf 12550856883) (lf 12550856883)) (lf 122610110881991) (lf 3260685)) (node (node (lf 48929945329673) (lf 136352864600136) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691405471) (lf 6051252716781923729434) (lf 106115691405471) (lf 106115691405471)) (lf 1826911) (lf 3342663)) (node (node (lf 10625473221738958618640) (lf 909801896485748744) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8412670172896167501956) (lf 7969849220534656024624) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 6913040457) (lf 11543863340))) (node (node (node (lf 1122439) (lf 1026930672914726936) (lf 1122439) (lf 1122439)) (node (lf 792728653582860428) (lf 891789696731086860) (lf 792728653582860428) (lf 792728653582860428)) (lf 14966972615) (lf 16712130791)) (node (node (lf 3288604689) (lf 8486529194683838267446) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503480342) (lf 792724797103849492) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 66526426882121) (lf 3293463)) (node (node (lf 102815008776339) (lf 8855419057754612645974) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691389105) (lf 6494019610548032061466) (lf 106115691389105) (lf 106115691389105)) (lf 1826977) (lf 3227993)) (node (node (lf 11476967587) (lf 5903651732698609958920) (lf 11476967587) (lf 11476967587)) (lf 8486466157489704943750) (lf 15906463915) (lf 981890281211904064))) (node (node (node (lf 352267) (lf 1080990361923141656) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 7305604284502109274124) (lf 11879702699) (lf 11879702699)) (lf 1728595) (lf 140754200232120)) (node (node (lf 12013723795) (lf 131953878499386) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 999907975236206612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14564368585) (lf 3309863)) (node (node (lf 121506572230797) (lf 131956831289446) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624713411) (lf 7969849211738563002400) (lf 13624713411) (lf 13624713411)) (lf 15504007363) (lf 3408249)) (node (node (lf 15369281669) (lf 6125057697579801018376) (lf 15369281669) (lf 15369281669)) (lf 13490512009) (lf 7315497005) (lf 1080980467862077524)))) (node (node (node (node (lf 1138823) (lf 1080990363466727526) (lf 1138823) (lf 1138823)) (node (lf 401417) (lf 855785093397463048) (lf 401417) (lf 401417)) (lf 12249124504285601103884) (lf 1080995317645164718)) (node (node (lf 7527046286980775231620) (lf 7896161312436369653788) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607889) (lf 7969885229540465754124) (lf 132504104607889) (lf 132504104607889)) (lf 990910679573217476) (lf 3318163)) (node (node (lf 963857191810515078) (lf 117661166649416) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 855786745484361882) (lf 7969741119849947774998) (lf 855786745484361882) (lf 855786745484361882)) (lf 6241820701) (lf 3522881)) (node (node (lf 12819112095) (lf 7969624018563054534664) (lf 12819112095) (lf 12819112095)) (node (lf 125907840344261) (lf 909828290939273254) (lf 125907840344261) (lf 125907840344261)) (lf 131407143526567) (lf 1138712))) (node (node (node (lf 4630683653) (lf 1080958476085461016) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 8191264170624869285896) (lf 24741897609229) (lf 24741897609229)) (lf 6375989323) (lf 2023603)) (node (node (lf 1433735) (lf 8855401020266358947884) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 855768595756695572) (lf 12550824083) (lf 12550824083)) (lf 118211661586583) (lf 3260687)) (node (node (lf 1269787) (lf 9150611993433217990732) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 7010483408616565243930) (lf 105015911309471) (lf 105015911309471)) (lf 12913148743045081579550) (lf 3260747)) (node (node (lf 10805829789) (lf 5903633718300100444168) (lf 10805829789) (lf 10805829789)) (node (lf 98531217785703672605851654) (lf 882809992917844030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 843849) (lf 963870384875814966))) (node (node (node (lf 1122313) (lf 13422362648) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 1071933684510261260) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1695949) (lf 16577781943)) (node (node (lf 1187981) (lf 126456051843126) (lf 1187981) (lf 1187981)) (node (lf 135802505339063) (lf 792726996127137812) (lf 135802505339063) (lf 135802505339063)) (lf 48933972287513) (lf 3162395)) (node (node (lf 6862900449933387776138) (lf 136353804124246) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115288670369) (lf 7305793443383040573466) (lf 106115288670369) (lf 106115288670369)) (lf 1810593) (lf 3244383)) (node (node (lf 12013854883) (lf 7010456377123196321800) (lf 12013854883) (lf 12013854883)) (lf 40136939708425) (lf 15235375275) (lf 981894679258415176))) (node (node (node (lf 1400971) (lf 7379472334386467536924) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 6272613637970259607564) (lf 11745452199) (lf 11745452199)) (lf 14430150867) (lf 1007677)) (node (node (lf 945853788618670227) (lf 109964048269376) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 136902151184567) (lf 7010456384819777716246) (lf 136902151184567) (lf 136902151184567)) (lf 1117012018962530504) (lf 3309867)) (node (node (lf 990879889489084556) (lf 882782501033508876) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161600707) (lf 7010510435711887654948) (lf 14161600707) (lf 14161600707)) (lf 1876069) (lf 3187075)) (node (node (lf 127005875298467) (lf 7010501413119470108680) (lf 127005875298467) (lf 127005875298467)) (lf 119310502109321) (lf 1941677) (lf 981902375571374166))))))
set_option maxRecDepth 524288 in
private def p21771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf0a0a4c075029107f602981fc822f014408b411180a20442089c051022504560288114821f0144087440980f21022045c073011512663268498892f193424b440d80f21032186c67b06190c2e33d830a892b193424a4765864e2f52385c77b0e151d5e3c387848d371dcc34d474f8ee61d5a364c7730d911ce63bf8c8a8e431dfc39c471f8e421c7a388c7210e211c1639087048dbb1c8436e47458eca1d3a395c7650e891c5638a872a8ec71d8c3b647618ed61d823acc76b0eb11bc63b586f08e4b1e0439246838f1a1a0a3c4c78b0d051e163c286828f071e0c341469d8f121a0a009c69d00251a6e34d8012998f0c1c0c8826d0661314e079805118a5330e0c38cc298fb016c63e4c3380fe30ca5fcc05d17f110660408418813f01ec04f409b80f6026a101c05b0405082e02d820a840f016c103420580b60812104c05b041108de03f823697df01fc5f743d180ba0f4208ec0590239048e02c8122824b0164092406d80ae01b204cc07b0131025e03d8096813b01ec04e412180b2048208fc059023d01a602b806897bb01f45ee416180fa05820afc07d02bd059603e816487a701741e943d580ba0f521e7c05d079d30761be8c1c980f01146034c0d808e3032662c28918ed26de09c81b6933b26dc0b7899c998701d4078816b02891dbe2bd80328e071dbc3814cc18866159a65fc3630d16181c0fc4cbd8d2e2f92369c059033a04722b2c059033a1b4a2aec55d0aca1a2a1ebc05d07ad32ee2ff825a997303a423a47138ec61c4a3a1c7150e851b7e3bf86de996f32cc1634cb580ae011403446bf859a238229dc76b0ec214ea033c05700cd02ae35f80aa98db010c02b8c6c99670114608406789e2019a614c045185132c6075844b019132be0758c8f889a0322032c02300360192621c3070fa51b4e08e8019188501be023806e8d971dac36546bd809e02ac02786bd0ee61b4c647810e995b0d3c0da4cab8aa61322654c07717e1329e39686a6994b1b843974ca38952152a650c3730819327e0758c9a993b1cbc39dc7810e75326e03f82770191316614e80c88e6302ac62c81108d7302ac35c86bd0efe1dcc353873100c6000c1de4c9980b609e40644c95832201d464a47b9859a1ee264bc0eb0191325607982cd17e1324e05a82a88d871b0c0554c918a0614fa647c2cb04053236147891099171ae40554845865e2112644c0830305321e027803907d6018a37fc7630dfd1c9e3b987268e6f1c5439b4c85885e0eba35dc6bb0155320e02780cd0112018c640c6ab0d6908961838224988b016c6224c7f84f60d1a387c7870e1d31ae03d80dd049e31aa63ec27904051a8e351874e988b09e46224779852a0d423a4c77b0ef11b0636080aa8e1b1e1c3a446a586a21a943864c7b834a0d2a63cc1f9058d1b1e36387810d5131c60228c7098ef113c0644c6581b23192638c05718e1312e02c81a918951be63bf86f898eb153c2644c7380ae03941fb806c8de71dcc3794c7181ca0192637c6ef0d571dcc3554c6d81b201925f8c0510156316408b478f8f1e1c323b8c0c506951ace3c086b28c7318e43418bf10ee131ae02480968df71e0437d4c69838e0daa633c18702da02ac04586b90efe1ac2632c07b0086025a350c73701561a843614c638d7a02aa630c7730e61317e1b984b10789317604084490191315e62b80aa98b71dcc3694c598da61dcc35e4c578d7e308c08746cf8efe1b3a624c0ab18921a9a372c76b0dc931561f783b098a7063c08746e18f021b82396c77f0e59058e03e816298a302c4150469981561ae434c86f58dd606da36ac6d50ed61bd2627c6cf0efe1a9a626c6ed0def1e04363469f8d3e1bda625c2dd02390ffe1ff806a82cf01f407a816698931dfc35c4c4780b60a14622c1d5040501ae02b806a97fb011c5fe4c4381c201921a2c07d02cd0d0e1a280c3068531060ef81e10c8d1a8e351877c987f0abc16247178d1a19ba352c6a50e2d30f60eb804903f130ee23f83538a661282169c35305a630e638b87078f1e1c1a333c6490ccd1d2e08682d28dd31ba43bd874a8db71a8c36d4c378e8e1d4e3c78752853f0a7c14c80c8986b04342594c33850208da618c4f9185f1a3c3374c2d803200bc1d74c2b898212f407f4c2980ae038c03244cb86fa132a33bc68f0ced309e02e83d10cba0f3a612c73318471dac36a4c2185620b0a60fc0bb018200ca0ecc1d903b6191a60ec05d08a20f3a60dc05d0cde195c32c83d69833015c074840100cd305e22d80c8982b18ec32084c69827195c33a4c1181c2303e02b8064981b038402b83ff00cd1d6e3bf875a981713f433b4c098c161a2a603c05701c601a2602c27d0c3d132e040845108311316265863d0989159e2b3855f0d1515562aa854d0d15300e26384c50cba30025fdc08106ee2fea600c44b00ba0fbc1ba83d097ff015c22583f707a12ff602b80e507fa019a5fdc421089210625fcc44b07ee0f3a5fbc68306a21e143c3871897eb07dc0f7803297e714d43454bf18f1e1e0a5f7c1dd046d2fb633c85190bee2fae1218be98d061c0c3b7878897cf182c5f2c52d0d152f8e32282c497c3118423880c897bf192432784db0ccd2f7607e816097b7190431e85b10b560a1c1014bd98c9219443334bd78906121401943098cf60ab4197832106112f5614985f10485) (ReplayFast.packedGroup 6 0x8e4040807b002e01fc014830704762a2454cccf103f108ee11f823b153129c603d807d047e08ec5384a89951208f45c24a7f8d2e1a2c11c80b9016e02b42fc82a506960da2537c07f14de29fc0b6816f158d29fe537807b00fe29340b58a7e986f01ec03e852f038e05fa59fc081002e01fc0148b3e968f020403f85f51be12d1623d84969557020403e852514c12a8e5558aa306b22ac2551caa3148605b45524aab95560c1c551474b8caa1d2a59dc47909aa125a259c51f0caa043426a8101096630dc24b4af980f601fc03e8a6b168a08f45a34a61890214524c2c985059a2a8c57c817114c1261603d807d16722ae40b88a6c861b19ec03f807d061a261466d4abb8c0a096a537c07b00fe01f45378b3b02e22aea6fec25b017202b41544dfb83e609726fccd050bc937c667887f0967f33c42f381f91537190c1634a7580f601f4387c70f14e92a0e577816f15351c3e6f88acd02de2a0a384c70f0e1129d653a8b3e9bef01ec03e8b3d14e605c455e4df5810201f4243851485a70c8432882ad065e0b4a6f9c6590ce52afe01380b7023929d655f817114e937c60b5816d14a52a1e0b78a869bdf09fc0ee8204989f321c627810e9bdb075461f8c7c9bd709e46f341e58096026a0f1c1e303ca191a6f4c07704c61b026f3c1d50409327621e8373078a32742064de581ce0d7c1504de38b360f0a6f0c0dd0496026a6efc0e71bbb067c0644ddb81ce37660d080c89baf09dc1248dd583ae08da16bc05905ad374e2758d7c9ba3013467c4dcf9b7e032403e831c9b9b0c9c1498bf697772eec1de4dcb94b604c45214dc98bd217f420c4dc78d1e1964279866e9b8b17f423a4dc38426292a31ac213163d0b5e02e84c4859f0b3c31a82d6828b063c07981449b8309ec1a44ccf807e333a6dfc07f050203226decbfb14b136ee14282029b73124c27246c787d2124c36380629b6f03bc0798a448d8f1b1c082473180a21cc26dac04d006536ce2bb8db18cbe191a6d7c26303a208ec1134dad888a16541df4dab834603d40924d9388a2364a6d4c2530557037404d42a3855602cc1514da78a6a02540c14da584f60d2a6d1cd0906d53686295868a9b3f14ac63d449f8a56127a6cec68d0ce1366e24385109b330a041a44d9789f236226cac5f90d15364e1be83d0876f1a3434543ad875a00741db4d9181be026a6c7c377075d3636337863b0b15362e347868a9b13149424084a09b0f07cc1634d8585620b1a179c66105e5360e23f84a29b030e842534d7f8c82162c2c4804d06f20eba6bec47f094135ee117831c9af315bc2f04d778d2e071c1b347458ae600ca333c7450efa199a6bac281068d35ce2b98571006535c6240850e98b30a5c62c4d6f838a06fc06447498e922f626b6c293048935ae11785e29ad315bc2c54d67845e0c5a6b2c22f1ac70ac418b4d618e92199a6afc44d08e6032263dc6970d152d76140831318f52cbe03c84410e712c06025809895ff2bfc0c78b2e95ff2c0457f819716b92c060ca819103322c02597c19303222cba6aec6b30e5d356e0cd81c50a1135660d080e9191d355e02884b10ee6309408b4d5582e202226a9c5750bc10cc6133834f0d821c4c1984d518a5e060a6a7c03907be0efc5ddcca700c52ee65dd8bbd07d22ee25ddc3df07c62eea6a6c0430131352e0d180f502bd14262848bdc9a9303ec158815e9a8f068c08e4d45832a0b340874d43890e148c2a0850e99d30dd42608ce899e317ec6784d4182be058c07e850e9a7f0a9469ec0c708e934ee2b0868a9a731004036476f8afa1dba68ac27d1a2916762ce85a30c8d34de1c0837f0c8d34d61bd83ae9a67112c1e8478784a61e1a698c2af058534be152869506cd34b622b83d69a5701640d480c8990332040454d2983560472693c5fd0bcd30e661c83509a4b312c691c019181d1bd636786f49a43005c6074d1f8ade162268ec27d0541346e06181ca8d6f022435b8d198de206da68bc62f0c5a1a2a68ac62b0551344e1378c629a23039c23a862d0acd343e1a38349056e0c72686c3370191342e32182c49a1309ec0d68cae9a0f06b460b4d058c3e340e2ba85e69a030dbc1de4cff8c2a032267ec04d075d33160d48059198933ee0db808b0d661bb267cc37b076533de28e868299eb116c6664c178512305a679c45709820f52678c56f0bcd33be36486b499db15d42d84ceb8bf2179a674c457079d339e36f814699a7334c081478d8d561b2462d878d00c53396078810299c714c42504ce188960f3a66fc2c10c8d337612a868a99b71e3c3c14cd980620ec266bc1d903f133560888cd38d9e1b12668c4b1022d333e2498104999b0a2430f4ccb85620c72664c305068132c622c837507a13286629811c992b01146074c8b8e3e1a0a641c19f0395319e144834698bf17f43454c5381ee0b125eac0df085e026a3c6c10509a204421bdc37b06f2191a3c5c04904aa10dc04d47878bfa026a3c2c28906910bde0968c5285df0bbc31f82f68d7b016c35e4781819e319a112c07704491dfe03c8ca08a7f111c29f477b84e232523b9c43f18bd1db60398c828ed701746584063809e018a2c1c64b0b05051603a8144844f01dc113414780ea051a0a5c07502950f0602a83c0877f01541df408980e60222205c07908150ef602a83bc878b01541e243c380aa)) (q (ReplayFast.packedGroup 6 0x1a2a559c56107b21a2c2fc80c1015e3712510c685018202bc2198dd308e926d62b0855b0d1526ce1ec855b176a34ea2e5c5cb07b2009400a852d0a560ebc510805d00ae26cc4da83e915e126ce1f183db1365288602e805713722bd41ef8af28fab138c3cb45cb80b2172c51083e3156a2bdc51084b10a6e1f52510caf70a6e0b5c02e805b00b228845d78d031639288602e805915662bdc510853705ae01745e28bbd1a0712b44044bc58426172e57b853700ba016402b85cb1476274c25887d585ae20222e5caf70a6e288416b83d91a9e2f145da85cb09561a2c63d86930fa9172e02e805900ae273c34584ad0d1e1a4c2e54bc580ba015c5c5c3e107ce28c25abc4ad0f2d288657b853705ae0f6402e805900ae34445ab8a23139228941ed8a21176a159c68189ec96af14dc16b805d00b22e2c5e38b25095a2d5a5c5c53705ae0f6402c83df07c62c9c5e284b1176a159c5c587969a232bdc6888361017e02bc68b82a88b9720142e588069be30fac1f68bd09a2314dc1ec85690d16030405f80af06be344468b860b054d2ed606080af085a2ed423a4ded8a5a0eba6e9c0151b22363e302868a9a9f017402b8a1b07c228725a2c5171689348601280150766181c1d74af79a42015c02e89b515ee0fb42a78af49a430f9402b89bb07c2015c2a789b89a0704bc257879699df15b42c5478180ea1e022d9c6270d1516be2d9863b0b5d336e2988d7c97172c9c0968b72968304a43ce4a8582e22e2a53bca77168205bc5424a7782e205ac53b4cbf882617825dac025002a180c30083b093af14cc25249a58a4a1a2a4c9c993134e26340b689a493272ed44c9816f13ad2ed60b8816b13212e2e0458cef02092e060fd8b1896f318042c44b0980b2015c58442ff8cb60bfc21c42f58cb60bf417a4b7186de353a3eac7d5052a20125b2c9c7025626b25acc05b00b2015c5ac89c3026e2aa25acc05b00ae04c409589aa96af04c43cb4b49900607ec3df4b0995962c244d7805900ae2d1e09389c896130164565805713d92b2e565812d02662aba565cacb02522c2259fc1fd0daa045a57ec52902aa05f257cc9e9042a27aa56fc217043e2d9256ac24905412b1e294868a957b26b410b8ad69577017402c8057164a288c0968b7085eb016c02c82af05e92aae2b685b09547017402b8a2304262ed254ccc0f0036080a54bc52903052a4e1b783db0779203e021880e87ff011c1ff4a8b803a0094015803117ae128a53fc45907a129d62148a7186ee1062537cc4104052996281814a941f063c0798116906309ac0fe4811832a045a407c0d900d11fce33086468fe315b42c447ef8b1616240268d8e8fdb0ad416347d38c16025412d47cb872e0e9401947b78bea0c9c0f4828f048d1ebe025809e8f3f020403f8d028f1328145cd83df17391cae1868a6510621cac2dd882a8e570c34532872b0cae29c4418472b861a29940a084390e5620bc2e387c5102d1cae2e6814108720c342e287c5103512ce32b84398d2219c2186c7d30f960c3461b87af02821a5c21c8143096611dc33944b38ac637da21cc141087111de05d80b9010201fc31d86570bd110e634b84391022148c20f808100fa144c28a880d0ffa14dc23b84b30f3d1c4628f8101167518e6296869718bd0c3618688348bd713d46f9456b8cae19c228dc0b909e700a4101441f89e637ca186c7cb083e367c3db8abf028230dc3d782ad0646192433d807b00fa17ac2b5851b02861a0c1868a7315fa1c4411e823f06162d645a482cd1bda2d322b5c41f08732aac408441f8ffa1edc0a08c370fda1ebc28f808100fe33c421c856b0bd617e420f87f30b821fc220fc081028201ec03e808714e6050c20f8be30a29107e043851f0646192433d87890e56020403f8cf1101e0e3c20f456b855a194419186490cf6020403d807f00fa179c320856b0a2a18e40438a730286204221cc08100fe33c403d802b002e17f421c47ed8d120504040801700fe00a467885e70f9f190c0fc82c28c732d1c3f6863908f61fba3d8c6010d1517a62f385e90bf2187a3d5c6130c611e9e5658abd02da2942106c5f90bc9050655f8301106a05043d8820d0f6d10e621c8467076508363e587cf0f5602e4014820306be0d5c3e28a0f041a17043d347c580f601fc3048dfa8f5702e4014820306be0d5c53287c500f601f40bd87ab041b29bc53a830704191f3e03d807f19751ec60a087b114ca1f3c1808a718b9a20d2532c07b00fe0a6c55d4a0f80f601fc03e817b03020d7c344825a828305043e94a0d80f601f4299818093f314ac6e94997958605b45244985810201fc67847bd815a34821b1c5bd0b8e204a106c07b00fa261453a414182821a2411c8b3e82832afc18088350472020400b807f005229fc1af8c11028208345388a9915f1083605c8029040601fc03e8b4b16ae084c4ed4141802e30441af8c37017200a4101807f158e05041b1820d140208645c5420d841e08345064363817200a4101807f16f22e0410989f882832b1c1b1868b002e30441ac835f017200a4101823900f601fc0fc8cbf0b0e1804507819119b6050454987bd149a265c5458a65152e03541668129189d1ef603d807f00fa05bc0438aa315aa0b343de4a9380f601fc549816f15bd336e2e687aa941f01fc5d88b8f0426283a563c35906be) (q (ReplayFast.packedGroup 6 0x5dc12e47358ec61cd254cc8ad11820434420474581c62a621d4c5910b160ea43a24e138a1a191a708c0e71a360a82707c65d0796130a706c049013d2f4e2948bd29c1703ac1504333856e0ccc18c4e0980920262703c48f02ba1442702c65d0b55380e15b8db29c030adc19f83169bff0c5c0d281609bf72f5c2504df7818a0d226f9c531074e12926f8c0c10fd137b614081a5068d11a623480c89bc719642614ddf8c8218ec2614dd3873e1fc26e4c1a301ea05826e2c0eb055135e632b85aa9aaf00cc15f8d558916191a0fac3a903ea163a54ec19b01911ba606087a082e71ba40b946b7819e1ada544c0cf153908ee11d8a88936f034c4db4d4f832e355a599c07b16651e562ff87949a2303c46884a9984f22a626a6c3e51be129960c98a649a8f11146f14d3b84f6377a690c03b1aa90896136822499b71104206477f887a1dfa29fc1990a7d1dce02a87728edb00d43b64bdf8a522f7a5dec1df177929de0d38a76811700ec0454cd5833a047a642c0f51a8d30ee3008d688f0f037c3c34c0b8d1e302a60bc5fb1af1107e347841e8a13069c2844bef84fe2fba5efc1550a252f4e0aa8bd18a22191418e4bc588b60a0c06446a38d462f7a5ddc1d504051ae613c820880031ae4000800b17752ef616c8206977307541034bb58ade17ec2c54baf9b92178a5adc35f13652d0e158831887830dbc1e04a8781be0272418c1d310612a0e5418b5a946328c45438b4296d714ac2504b618cc2197c1e94b5f8cbe15b42d54b578b9a16ec4974b4181c60aa259ac5cf0b9a24a2599c05701b2305a598c401101d2c7606c8d4c95ef075c0fc4ab38a4612042884aa18af200ca534c37519c128e618e834a9367039c0e582a10552266e29787d58d26363a176c5af0b560bb432e81248f2b08bc12c479384f208122e5c06d00d602d400e83ce81832acc4d987950b960f6402c87d507c60f7c59980c114d2266c587817102661e4a4cdc3d90faa0f8c02c83df13362cca3eac05900ae0f644e983db139a2ed45e2855505ae275425587d51b16201a3eac05900ae1f544e949f3855e0b1a4d9ca39136627cc2e5879500ae1e740938aa095e305d404c4aa18ac60f744f8410782221b4437b8106936726cc4f94a9f8a2e11ec24a4a9d80762ef253cc6130b5d29de285816094cf062406b873094830d5c1a449f38b962d044f94a3182e205ac53c49f393e60f843ca49f393e6015c2e58a3113ea1e541ec83dd146a03044cf81710f2735443c94a3193e61e5402b855705ae28c452049f380ae1e544f983dd146928f63038bf293e7015c2e5812713e627d2060cbb5018202bc21784750d262f143454a3987ca1e52518c4b10f2d1e8e0cb84b102211e563d189f30f2928862108bfb143736241d749f387b2266e5da85668f471e543d1805d0ac637c23ffc293064e0d523cac7a30f2a016c02e821716d51e6624881048f2b1e540c4805900ba063459a87a30b9604cc1ec85550a9a1e6451081830f251e563d185cb0ffe1bbc4cd87950266034c01b805d07b2016c02c8a1b163a03bc3c689f3175d286e3ca813307b20304057821313e61e4c50d852f08ea1a4c6e94a1b817e02bc02e8da708d610bc1528bb893e7156c578499b8f46172c0998d510f321e4a3ffc7a30b9604cc06981b70f3302f40b4802100ba172c3d1879514ee0584291817102660f643cc8bb507d62a723ccc05900ba299c2aa868b1542158454f82d716ad1e560b58169026601741ec80bd015e01640108015013214b4217842308661ffc0b08d430f2a2cc42aa8af117a62d5c5e84795815e005404c8433084610bc296809707b21554578850f094e19143ca82c7071a07cc3cc47ff80ba0f645af8af107d22d823d1c05d00ae172c1ec80591446273c0778af70f4628ec3ff89f3024e06240888c5b0dde156c50d80cf1335286e2ad805700ba01644e78189024e06dc0b8899b95e2266a045c171019e022a3ffc05700ba1e8c2b18a3a8f47015c02e83d9004a005426787a30922124c26e8a31075e1ffc51c852d143528e602b805d00b2273c09584cf017a008466a879713c213142a081609437348434585590d1e0b5c40347ff87b21e8c2488025002a017402b849314620ebc6908059139e04ac29a87ff0306133c3458a1b0a6e0b5c3cb4a1b80ba015c51e47ff87b2009400a8c848f47015c02e8059139e04ac26780bd004234ec50d899b0f4627840b081770f2a35f43cb47a380ae017402c89cf025634ec50d899b099e03bc06080af002a063c08886d10dc230ec04c80970c1633543d1843119b61fd43ff84a7028629d451c8a650d1628f62ac8a3c99b7182c02e8059098a156434547a38f4a336c3d14cd580ae017402c89cf025627cc0b587929877015c02e8059139e04ac267879518761e5a50dc05700ba01644e780ef143627840c78cd51a21286e01d805700ba01644e780ef00b6282405f80bd004205841a28169020a1b1436486cf0d6a35140888a2901420624189808913e6284411c823d1bca286a69dc4cf00ba01646c487f50a821312688c03b02de0412681c6c90dc52f1601280150a5637b25dec17119f52bde02b805d00b2273c2e58af713e6049c3ce4a858076033c5424af780ae017402c89cf0aae158c51e84ad14752bce2c486410949172e2e58ab38ab62aca578c5611442) (ReplayFast.packedGroup 6 0x29a201ac03500c53c5e05880c508e93c5600c8f1486170ab41854edd9936358a763c1ab024526b676e8ec713593c5601783b09e27049c5284f11973a0b345e04d3981ca34e2787c5ff12053c360ee827f04053c2e32b86590412030c0914eb781ea3ada39ac45106fa0f5a307c7350c1d3b6e2fd8eda9e13111c3084f07850e0822782c1a902453c0e17e8d9c9e03114c20c4eff8c8a18fc2634efd8a72051c370875c9df715d42d64ef9889218542f04ef7882e143a77ac2fb187d34c617d8d309de701347564ef180be138a777c503169901060cd815e80270dc402080129d8b00dc078816b01a6051c76280629ddb065c2568ea69dd7110c5494ee981ca015c0d68c8e9dcf10f41b983bc9dcb0fbc6744ee381e2061c0a349b7831a26da770c0f514ed1b1e01b86c699a3065c6684edf81be11242118099003a106276ec133025a2ab276dc56f0bc53b662ba8d6a9daf016402b8ed69553016c02c805713862c140998aa89daf085c4d142d1855a0cbc1684d67856e359a76ac6050d2a0a6c31848fd8ada017402d88fc9ad717fc6b54ed387421fc2768c5a71d053b360938ecc970717e45c14e778a5239da599c1ad166534860678d209597148c56541538a52054a3c6c12b0f19315e0288c568663062c1984ecf807a0f841b7858109260e4a766c1891d4d2c9e14a8bf694772ba45128129164d28d66a68a3b14693b2e7428e8e9c5718f431f80fe9a1f01f403f80b70172343c71540d981b2026a764c571073a1622763c133024e271a762c6e10d5116962d28646848318042b787ef04813b0e32f85b09d130eac7444ec183360d12750c2bb06893a5e75089129c8f00cc0a88e229b3719847234d5583ee3a5a0cfcb43033e36625a3c2af1b652b2e2a08d9a93db2b2c4f68b47135d2ec61ce848309492e0e30985e2952b19746aa42419d3a30ea11dc23b17622a541208b829d5b020475646298b5e39f460e415382a618a23f9c4870fe538a673e8e289d7f09dc13e85e29d7b1fbc60b4ebb84ee08da75cc04700d53ade0d1811e9d6b01342c447ab8c021eaa47dc2b511f531460618c509d670c844574eb18a5e071c0c14eaf834a0d12756c37700653aae1bb8b0f889210624dccb0f15a226e40968ab49d53001c39c4ea781de0442587c9f513a604cc58749f5824e04a44fa438387061062752ce9b1c9b3a3c7264ea38c0239b2236c0b108d93a8647c832f11c53a7e54d858e9d3b15bc3008c170bce075c7464e9b855e1fca74cc6431b0d28ee1ee8a3a829f053c2884a3d83e63612474ca3d15dd0c8e191832711d13a5e74582c49d2b197c74286469d2717dc1234e918b7a24c2747c6611aa93a362f38617046d3a2e15982b500653a261ce8e809d0b0ae47424bd580962f52743c48711ed3a1615d80329d070a1c1024e818fda0b1c15980329cff198424582bb0c8d37ee2998dfa9a1b0b2416382af06052f460f9825e947b2cb40948a2c8003015400049038a5e362a47ec6570b61138e2718b95042e285a47dc34502f523de294850e8fa7238419788f6899303dc2644629891e1442271c21503eb087c50241ed8ade17fc11785e309c607b40aa852917a20c6c14481ad1a1d07b647d84e30ade17fc11785e70102178c04a8535147a07d43e9841104ba09f431481ed055202bc073803302a205fa47dc56f0bfe08bc2f185e708aa10641bb81f30b1d212e37c86ea866b0cd468648498bfe211e2978c7a89c708bc0f982b11ac60b0c1ab879489a3211c27184df09a2212a423c90311f6136442444e3908e135447e44dd89c2217a26bc4d71cfe137427188669cff135c48e84e110a9135e26984d7123939f632e85ac9cf70ac416248719cf621c426f84d5123d39ee4a2886b09b2246a438c85d09a221c2261c4c91a52130a73cc64f12b91ece06087b29cef055428a4e75816602c41a44e7386ea0f4a6e7c46508e6373a738c2b11cb9395634b8957838e14bc72a818288f711ec23c8956986b11e461a4e558a5e3952736c6931cd939be18182c29cdb14bc3454e6b8cae39a634784fd0cdd11b605a854a88bf11b422f80c89ccf19743238aa18aee2a82732ce1d0065398e0aa83189cc30e642524e5f809a0ec46bec03103f113b62768d7c99af013466b4e5d86060b1272dc30318411a7605587610a71090e34e870303d20a3c1218327051e2fda72cc5351ca51c5e346865b05fa19c227ac65909ea1c5a72bc12916413956219868a9ca7180c1db47678e0a1d9a728c0e1030511a622e846894c314cc0aa8a609c9f043414781fb162d29be1438a6e9c930a3c3418bf70e0a090e1968e49048539362448bf49c970cb4724c2211ac5391e24486469c8b1bdc3974e4385620c041624e4185fa30fa71fc1f7058d38f6717804b0301366618e8d99063138ee0ea85b09c731a141b54e378ada38ca71ac287040538ce1e58e049c6318046774e2f82fa060406d809a9c5b006c01883ae9b6315b46d84e2b80fa007c7114e29879e16ba713c19f02f9389606e82a49c470c6418d807f057f0af415f80329c43031c05a82a49bc70c5c2ed8646989b041462681b69ba716c42d6876588b20f3a38ec6071ba50d463b287030e3a0d42277c47f09de378a70fc2790c61387632f85790c8d386e30087f09c3319743234e17856e0cf418b4e158a4a120402684a482ef)))) (q (q (ReplayFast.packedGroup 6 0x206e1b78dac822b06242578114902f01341da48138c263bea406c00f077920064008217042227f2400cb7d043a28123efc31d034a0c5a3ebc7d7133208544ca47d7842e087c54647cf95be2be23e6cd390a351dce3b98b63042e279a3b9c21d042227a23a0c6430bb628e2279cabd09e608544d5451b8ee6146c3a087730a3627ea26cc4d9113e137c44a44d989b2135444947c389260f6c42947c18b0224623dec8d311de0cbc48347b991e2235419789088ee7086c10e821114051d0610a89f68e7f17e475f86170c611cae47f83290642221a38bc67b11d901be071806e8a0b1fbc1d644f5884a141478f449787de162223cc47909a6125a00fc98509ea261403f8b3d003d1b9630086931b411a865188ab88bd314ac27b8d8086c713dc5b5401f86c6007a27ac01f09ea173440b44f58b8e007a279c217043e2b5a00fc01f017600ac41a8dc7079e39ac1eb44ef8a461a2a23bc60b17e50bfe31f86430b5502b62f88dcc810b04a4573401f810a11dc17f801f09de196c05c80ad00f601fc78182fd0552282433844ef803e196c17f80bb017202b4040801700fe00a415082af1e060bf416186711de207e434282051a0a2d7a173c997156d01c653d8b3702de2b0a00fc9e1003e13bc1738c9c803f020403e801f0a46144a00fc2ff003e02dc05d80ad017213cc10b85e90692020403f807d00e22d2c5c88b8f0a061f343eb832f0f8101c617f801f016e02ec05680b909e6085c2f48abf00fa0d2457f804f010201ec03884f516a62d445368afb169e10fc1f280cd096209b43508ee689eb2afc17f80b9016e0d2410f8217003e02ec05684f30102310c5d48b1b174e2e5c28184b107ca0aa43ef84f5100117a605c80b7069201fc03e8b93175a310c5aa42ff85fe2784395451b842e087c10e8b7a829302e405b814888ef01fc4c2881b0b7217144128b3d105d02164c28084868f05bc53e431f9492160452a42e7810201f431e816d8a461452042c7bd010905264f08346810b0524042816d1026209438b85c5104105b62dc881c8293021423b8149017200a410580b700fe01f450089d902da190c51c8a07063e310a0b6c0bb0172020403f85e8829316644154085817202dc03f807d010a052431f865f147105260a485750b5505260b68ced010a02e401482e70f8605220b6c085017202dc03f807d02da190c51c8f03106905b604280b9005216c417385b1010a1f0c6ce8834829302ec05c808100fe341434286710f7105160b681b6810b11dc02a808100f601c403f807d106a1f3c55f89df194a2bfc0a289bd131e27144ea89d10a06110c1b9840d04da140c18387410e7e1d0c37f86e50d8629940a48085001a0892277c0bb016e371c2a541458cae1f3c55f89df0b2601ec03f807d09de26844f28a15060e146c39786e1028a05bc4dd451b810228fc1b9843d0056005c1df83d907ba28dc61883b289df195c2c980810056005c03f807d088612c428d89e314260c1c3b983c507860dbc1ec8a33076613bc406477380fa02044f1807b0e5e1b844ce81448a37164c03d807d0ee61cbc37089db0a36264418380f314c9276e3b987330ec212c4221819500fe01f464889da8a37164c3b98c610886065402a80bb017201c403e826d1422318c06889dd0a3616bc3158ad093bf164c040807d1456277c65289cb142228ba652c657193b1a3c2a7866e942312c42818c9c8f9f195c05d80b9015a020403d801700fe00a417f82fd0ce21a143468d05055235e412d87ce94131a1412d47b98f72206a4f0c07f00fa332a3f1c773194a29923dcc5c5105d11de23b87b910691f0e05c80b700fe01f416d8a388f73195c7a682fd0cae02e403f802900fa080c2d886430f720c740a047b9817200a41018a0900fa278403f8a11016e009c18e811d0682273c51483070f7111de3f18f4f0b7211dc05c8029040a28240fd82fd0f853d3e2dc881a88ef11dc7a6c68f0ce11f8e40985c90b8a1f8c23788208753181c1d44c658c0e16223b3c24b18c9160e2fa82470ece160a7a5c0ef032e0442089c0ef02253d263968754994f329c7734f478846037c22484749e8b071c2b44f438d66022a7a0c4031e7f037c2178b009e7b06547534f3b8cbe0be279cc5750bc53c1e117823503f1378e78386b90c61142618a85091bc5132633d832117ed130e26484c283bf0a14623820303be0b0a25bc4b71839336600d8cd885cf0b9c1014f3785660b0a79ac60903e633ba799c6090b153b2e76580329e63104c5ef4f2f890e0e0a626c0ef03123132795c5230a5e058206cc04301b1384e0248d909707384c18e4a778bfe08bc18d83170c8603ec53b85e6967b15d45c14a739e562cf45394f2d8c26354a795c17114e53ca60b8816b14d934562578ecc8ca70d7c68a42d18ca607ec16846a588960f52184c309065e1a92793c531094d1d5e326851f0ead2a065408a4a95a333b430f4ac599c22b0600e80689573296c560816d15a12a0655c816d158929ce540816b14e52cf60b78b3c92eb25d42de85c70b9a25a24bac97512de16ec4b549758b7217144ba4f258b9225ba279c4f301913106104820505c63102791c02b07613c86079811083c7078c11b4d41834a0c4c6a04f1f88a629c278ec3730a06103278dc50102c130ce0f18c32885b1a2c2168d171e3303ac23a4a6987de) (q (ReplayFast.packedGroup 6 0x14fe36a88308a77009c001876a88d3009c01080030192014c521802d032e06240c78a5d148e29146ad80fb04ca081222cc279088f00b437943d797e20896165820683231b9c38986ff03a60b34112828f198d014e0298191149e09e452588af042e26320c8c99d00a602cc6914053804e008400181910192014c52983d7149608545278a5105ba0d5c73a4191816a014c52983d71496085c4c68d2514a103de21d845908b6115452b8a5d1e3a2962029c3d71496014c07a8a4500ea01940c880f701f2111c21d845908b611543618a5714ba29643a18f1c888f0f5c52580270006085410b8a4f13322632172c213131903e601080270006032c63b40f781ea29140c883d71496019401080270006297c07b80cb0192112c2268a5714ba166c07c87691e1103e62268a5d0892296428180a50a7503de52f80f5148a06441eb8a4b00a601d403285a9088e02ac631876118c203dc25480f914ae22b46a38a5507b23ae41f2898c81f312a407a8a45005e008401380030982297429f85010a0629646998469099503de07a8a4500ea01940c883d71496014c22386c10ec603dc52e859700ca3c2207bc447005e34b452b8a511d8e0f5c525859b00a603d4522807500ca0644360869f01f203dc00c82cb05ca20c40fe8647149a073c10a8a49149e15bc7838dd6888f03dc07a8447088a110452e8a5714b230ac39a45a9800616a432e865f024516a607c80f70b4b15d432343d791e21692132c5a10b52191a032c261005a0994032820284d703ac07289dc80cb0f5c52f806514ae0994076802700060b2c15d89e90b26167c30d82731d1e03e42478a430a9629746a78a590bba09ac52649e984ca0984477c02d04090f5e1328261005a080c13a88ef14a5019613289e900ca0aec132802f04ea09b452f8a4d0b4e176c74783d691df23bc13249e984ca09842d2c02d04050f065328a5884e7167c2d2416d82da123c2a542658042292c1398a5f0006113c132426b878209ac52549a184e612c42cd89a093cb0a244f1c0031481277e13e8c7693b7085452749d981a604e403149bd84de089a4acc0e500d9159634f8830834304bc52d40038006292c0d0898d137a000c10a8a4a8a7b084c52743c38c1626d2184c251136906860018185842e292a08ac3210611042606b80d5148e0c7c4c6406591de294a001c003148602c40618065131a303c00d88f1040501960018a43018629444ac82e11775000e0618109059601944c68003030a04b40308a5f148e25640cd81a103aa379c6db8a5d1da2164c52b8cd10962110c36c87370785042605880c30406006c0ea8c0f12b22632032c065016207fc0848115149e092610d8c951491019605880c300ca0812001c98d0162030c10e821f149229445278bbb1bce0b8416d8a430006291c1af8de50552092459e42f789563bac29e87610e65078629584a4830b0784523819d1b96061452841e18272294452d81858c1a030c10b8a4b030a290c1708203041215940f084bb1c0906160968a47021203ce2b18dca816f002c52683c50b2637ba001c98d01a6294c0c280c3017a02dc0798a5f13ba08745248a5103aa2eec6f589db05c60b6416585930b3e295c32383e513b229740d38a451b6e0bdc62786d91846295439b86ad131e018c2478003077e10f46de49dd8ca62632079c98d01e6194e10f8a4e81e7263406980f3148a069c52e84470ca6294c0c280c3017a02dc027821d149229440ea8bbb13b237ac16582e305b2295c2d0864701fa263c52a8c87189e3aa435349db8186169c6f349d981a6061405880c307ca12c4221800104ea099c1368a5f149e293431586bd84920a92079c653131a03cc52b844513b21af2079c98d01e627660ea895881e703cc329898d0d7a110452c895906fa061406280c3017a007c4c68bbb0596313c52a804d18020fbc7568e850b423a3c1e746bd81e601d40c280c30d79194e4c6826f04ea09a45268a53149e194c4acc21d14911bce16582028ca7311419f8dd687af11641eb41dd83ba3c3447881148783098c1378a4f14be03ac2278c98822b038c13c8205181e290c0238a550b260c7c52380e3059634e452d83e7025e01b41fb8a57095e045461283c08acb080c0168120863f29442b28a430de6295c4e2801f01c2015c6598c1117fa292418f801b0436293c13c87450ca634e46ac820514b613145af84af12b115964e288f10ac91bce07086f293a30fdc5608bfe938b292c10a89bd915e293a379c3f700d918462c9827f149a09e4527828714be01441308de90ec61842004c19500a20b340038c6317e21bcc00681fc800f001c0048b3e9377098413c827b1496294c0e982cd134307f436a8a0e85d306240c58a4305d2294a4cec21f131905b60d685dd02da152a4ccc05701c603224cbc54f14b5265603b826d18c50996132826b149e327c526499186fa2fe24c7c37b1b69242e52882e1148523d652488f38436293a46dc44311b62972478c2e114a123be16d8a5091b710f452c80811dd11d06144874091ab03b436948af842230a452448ad8b360dbc22283c4913f32ac2664887811a060a3d3ca730f4d211648688f5065e237a25cc8db12160cbc47944b5897212d4323482f916a22b419788ae9057210c422884e904b04c409b81391549208608d881d8cc2131a0a7c529029d) (ReplayFast.packedGroup 6 0x10ec2228443087a297c52e8a590a16106422f8467050e09f45258a4f12b20b92000c00714ba000405b800b1496043c52b80531486019407c80f714be166c00480cb14a503e606380b70016292c0038a5d021e295c0298a4301da02840848a4f034209f413b811714be293436b859b0ac903de05b800b1496014c521806501da0a241418a53149a06541668ca8816f001c52e810f14ae014c05b8a42819709ec4ed400b8016032c13c8a4f0212014c521828514a6065430840cb800e2974005827f149a01dc0328279149e04240298a4300a20a1452981950d861d0c06580c701da00b40018ca307ad032e0088a45021e295c280850b0efe2962005c00714ba0006005810f14ae014c5218021004e000c6ac844d148e03240c480e5131a04b400080b7895e265a000c00714ba0044522810f14ae014c521806501da1cc4000807907be296452a850b17f5002e01080270006032c6474007805a001c52580b7050a1bcc0038a4b016e0a140298a43032e043c52b84b10022291407e80fb00ca03b40168cd10db21cdc07b8bf100ee01e40058a4d14b20f142c9820b0bbe0bac32340f7805a03e205bc007149600b407b80b70212293c13c80f984d6164c10240b794a602dc0878a5701da014c52180f719a21b6439b8c5b000e292c0cb84b10022291407d805100ca00b45f88995001629341e2827f0b26082c179880a816f043c52b80ed00a6290c07b8cd10db21cdc62d80071496065c258805100ca03e45f88995016d03e60088a4501fa042452782791882164c13540f7800e292c22c8a4f02120b2c0298a43032e00b410386110405001e0298a43000e0b340a58a52800f0854527810f14ae03dc52f859b01f2014c521819709620194076826b000e2fc20a5c215149e043c52b80f714be166c07c80030596290452840f9821e295c0298a4301da09dc13d8a4d14a60b3429f8cd081ef085452780531486065c0878a5709620044522806501da000c13e80f902962fc407b82cb059a291c529835d01ce0d040a881ca829701dc03c8a4d0bba296207bc215149e09f407c80531486065c0878a5709620194076873117e23c4c16582cd13ca294a008c0f70022297c0108027000609f464b8011089e297a07bc01114be113c52780531486089452580f7059a294c165814b027e00bc00c8021004e000c0c880531486000c09f8e2b0022297c527814b01ee0b2c1128a4b059a294c0b68a5d0212063c032807500a2073c35d86e101da000c1a585dd060a0f020b6c027004200bc00c802d0e820d2c15f8d5702da0c720e7c0531486089452580f7059a294c1658a4f0296004452f813f021e295c01780190042009c001843d14b217740c8c34b057e28e207bca4f02960894525810f14ae03dc529819111b60b920c8ca4f0212014c521818f00ea043c52b806501da2fc425881ce81ef052c084801114be089452580531486063c03a810f14ae01440328021004e000c0c886bb0ef60cc439d84a90962293452e80f70192177452c8373081a140423641918042009c001843b01920394172414b8212004452f82251496014c09f8e2b1486063c0878a5701da000c06382890506294c52682cd060e0644198814b0886140452e854b091631d2008c2251496276c008810f14ae0894525859b00a6290c13b827b149a294c0e989bb059a26840e7c4af132e2972008c10f14ae0894525859b00a6290c0768021004e000c22380110196042413580c9149e0b34226844914a6294452e8a5906ae33243f14011844a292c4ed805314860894525801114a20b34529844713c500460878a57088a014c521818f00ca01d402886c30e6e1b0434f82251496166c0768c5703fa085400881cf149e0efc52483d900c2301c4c64447821e295c22282251496166c0298a43031e01d403280ed0042009c00182cb04d62fc42588215088e2972135c10f14ae014c52180ed0042009c00180cb019211342248a5d1a9e2962112c02d04d608940848793149d089609f826b0a7600b429e827f050a09e45268a53149e0894198453d84d623ba29dc10f14ae014c0108027005a000c21d84450886297c52e82870416032415d80ff091e122c2364447995e293a198c10f14ae014c5218075031e03b40328bf1095e296c2588a5d00a20c1c1988553148d09ae09f810f00a6008401380030a760a1c223843b04d60322223c053021e04fc29d828701f2167c521818f00ea295c028806501da00bc00c8021004e00b400180ab1846111c6688a0f14ba12a422d854b091e3a54101453b9c560bfc2d5864101fd043e0298a43021e16a45258a51059a294c29d898d0596000c29e86d51482293a36ac53b05c914f613d853c8b5314ec4c6810f059600b463e86528a770fdc00c806a8343014c5218021004e000c0d04469949e09e40c241a19a1203ac5298c99059a292a087c44b0032043c0d0806b1319068629d8652821f014c0878c230d5a0fdc4c6853b149e04241fa83ef1b96321c52a410f80a6290c0d08a53021e062429d8a47149e0c7c4c68dc3050a11a2087c053148603b408741a180a6290c0768195021f043c0d0898d07ea372a0d0c31f07f20684523453b80a6290c076802f0a7609f413c827b04ee297c5258a53149a16a41fa859710621a7c1fb86d7131a372c6a245a9879e0f4425485931022))) (q (ReplayFast.packedGroup 6 0x26b429c87cf0b9a072c48188188a7303042e285b90b8e1f9440f8e6b10591266280841888fb2d1429c875f18c234041de847d093127f6280814693f7191425249f780b2015c41289f5937e04ac4d349e98bfe1a2a201c0a100c50ed602e805915ca2ab42578ae2804b017402b8025002a100c23385670b0e0ed2169c2d30f39278e0c681b68fa3154c57e42d385a62c221a0c4e10ff50b4e0d88df100b2015c0c88e7b187e13c43e487d913c602f405f83411066015c1698085021a1ee2169c2d30fa127965f189d692d7017402d805912d5278e6058df092d73c44595492f846a0c72494c22f1af60c6c32182b7035a1e146b541e38c8e0c540f145b18b6225ac2e4892e8b6316fc2dc892885ff190c31f86450b6229bc17f49df8bc2179c14181e293bb0e7c63245738a66129a23cc51f020211e2173c57303aa162a038c07105cd24ce03e8a9c80e301c40b8816b14d5249e49985c7166a1744493493393ba3c9449949dd8b8a2cd24edc4511e5e3072463cc8d118d2746147829511892536325864d1299271627b89bb8a56129a4d7cbd70949268e6cd8eca9343124c2344393892600fc1c9499d8c8e1236247848d0065206e320881a933315bc41485de886b10d45804455821e11546b549978cf623e24cac5ff0afa08b42f14085810a287a4c6c22f1975222e03f8bc49017202c44549198a421474449490b808e0ed2263c487098d0afe1a182bf1b3123d606180b1035206746978c5091df23bc0bd48f382f6060c2948eae91e339ec61f834291df2a5c0b348db845e3b6a45cc63f0c8616b2384c709127e17dc46147098bea17cc45c42d1865e30e4168430b86161c2416848af9d7e3712456c39f0e9d005e00b8f22910b115420c48218a922082438c9b102622ac242ac12f134520c608c80fe905318746a9480b9016223a40dc0ff154120464bd829512250c2e197830a90170cbc44247e3934e087c564427195ce2dbc0938b2284db09c41368b8c8433287c5c38219041e2ecc35c8b988cab19544714145830e051229fc1870a7d103601c840c8f27196c785478f8bf23be2361c52b0d851af634b86bc8f1b093461e478381d634723bfc5311cc100d606680348ef704ac776476989563baa3b1c16b1dc51bce01586f28ec314946b8474f8bf6347a3a1c5f91e59059e0d181668e830abc726473581de1e32389c5f91d191bfe09589f48de7005c68744d789ae21c215cc2b91c39036e06d8af0828b033c0a246e7831e3c82013c449004d1b5e1ee881a850b0a1410446d586ea3152363c7830f1e0c2a361c4f909411b0634b8da31aed1af62978f448d470ca4593469f8a3e040435184788ca716ec44c46178656021c2908be9048d1846325864d1231180e1cf8b788bbf179c2f082830c3d17762b68e188b8709ec15280b11b490c1e5c68307173116a67868d63063a0a140d283488b3f0d0c5d9459b858618fc339458d855e3a922bbc5c30acb170449b454b831206da2a3c135199d14fe0998ec48a7b34dc1e7453b8166346a236c02d006238b41d483b2814b13943aa874f0e5a1bbc1de80a9014a06da234c44309560ef4231cf4909c9116639786a9077a02940314447865e23fa222c43f0a7110361f489b718de27621ebc0f10d8d0f2e0248180878b151c22584c487830abc5a38e64877f35cc0f9814a86630ad4090431f9a6e0f4a176c5c712550bae0f986891d123a7a174ccdf0ce10b96247848d17e90b8e3498d9485b33a2c32342878bfa32fa13fc57d01f109e6016801903f10116022806a84d717fc117825c84bf14c472942498c061a4c5f2422583ee3612105c5f91876013468f41fd8c2e33fa0eeca9b0b19074e1e58aaa839f073c2e68964839f17442378922834302042298dd8832b0adc750419194760644557813713910646098812b135d061674185e282db18143058474829718242c741178bf608d43e58d1e821f17fc11785e6821338546c240f98826349a07bc1f1058d03ce1448ddc81971a1c0c140538c3e11542f3400180a6263432980eb000102de160898e80030004029899c800300045274027884211d2008c2770d79000e13b8ad4800300042c980b68003014c4c6800100b60612000c01f00a626340008003042e08745258a4914a2326413c8c4503aa0b8c170843b05b200444c78a550896295c5b8802716b6291a05bc053131a085c10e8a4b1bd62922029c0b700a6293a05bc0e50491014e0298a5f003e015c001800680cb011c607405380a6164c2ca8a5701ca2742029c9c500ca20a46398a57088a2ff452a83dd06de0efc39b8055063e291c6f78a4d04de02dc17486c30212293c6f58052816f1ae45dc88f480cb31cc52b844517fa29541ee836f077e318402a860d003e0c7c52380570002000c2d78065008a075401985770b560bb432f8a43188a3c346238189149e29345298109132901963068c730b5e292402981dd11e5014e5fe8a4912b231cc52b844514aa0f741b783bf0e5e1bec072801f0006293447a81d1193209e423182a5047226f2013c12d12150086296847480230084521801f0212293c001805f00221dac52b83e501a6291c2ab856314ba1314258879717c22152010c0d301e6291a008c98d021211a2005c5ff04bd00261f28dac800f03ac4ef40018006009c010802f021e295c0088a450002) (q (ReplayFast.packedGroup 6 0x148c17180150e2e19e4491810b00b61204292810903da1fac04f8245082e142c7114245802a1204292856f03da09146788c170a2a08d4119850908b60574019861f0b460e741c24245802a055453084171c4507b61d584a4821319e4491805b1b2e24ac2b28934813f19e4491805b0a4a042c3f587171c0e358c08483b480b7005433c89230fd6016c2a28543013e17ec0f684131332117a0f6c09f0bf619e4491852303da362c49b41ed813e19e449187eb0e2e12cc33c892300b6150448f891d09a6245c04f85fb0a461c5c63d88ff0a86042c0f68a77113a22dc0438479126a0a4c2b785fb0cf2248c38b867d0cfe33c42ef851504420c546d8824511a21d2438041ed8a460554563815b8ab205f204fc6791246148c49a892b013e17f46c58564813f24ac33c892300b6247408589350e2e245c1d6838f0aee1a3c04f8155158e398c18d85d70c8a39da04fc9170e2e29dc44e88b7010e25fc04f80491b09016e49a805b0cf2248c291867912461fac38b84b30e2e19e44918e070a1e105c00a87eb0e2e2fd46c2405b9256016c2bb410b82b624d433c89230a46362c2fd85c51255016e48e87170cf2248c347810b113a148c6c5805b0bf617fc48b892b075a22dc1c78087150e25fa0adc15b099e19e449181ed1b1224720f6c15b09ba24da0adc6791246056c49a871703da24742408109057222741398577125617ec2b788db134a0a1c45b809f0aa2245c043898084e71c5c15881ad0cf2248c291893519ea0a242ba82730b3a3b0c1a48c7b0bf615dc49542b98fa236220f6c6791246056c2a0891f0a4624dc49a86331ac21704380892b0bf631ec34588ff0ab207b444e869f10bd07b638b82b10cf2248c33e867f02aa07b40bf831d116e020c1108d6c82b719e44918523126a056c38b87eb0cf2248c49b85c112563b6c18984b30a21056e00a87170cf2248c2918e070fd60a2417a891d09022acc3b0810902b60c4c20a85d50bb20d6c064805318f60ae473a42f58e2e1fac33c892305ea24dc49a8491091a1a142e0892b0ade11f425987ef0a1d12ce00a82e51b09123634585fb0b8224aa23ec527082603e46a0851288f3142c5a143b5846a0d6e00a848d1dee00ca17acd850562055479883cb1af638ba085cbdf158e175c5e940c1802a1dba02dc52718bd0166760818280af0c4c0b1402386020b2200ac023002a0c0406087e9002a0bd40858023002a1a442f587bf0966200c3cb805b00ae2d2402c8a0502522b62085c10b0f3a043400a80230966209c02cc05b00b22e021a0c6910ce60b5e31f82c4859b181c65e41bd8d2e31a200ac0151be106e64fd82c683230b1c32289d682770b1c32284a08217008c77a87c8817f17fc2f140bd86b61a2a00ac46f002902be3cd82c6802b008c77a80150f9101760de80a1037100563ce80150a6e017426784f109ee20cc3288bd90eea1d4c4048c350ff50176057805d068220ca02ec05d0a5613b40c88806815f00542ab80bc80bb042c011805900ae043409d80230d2e02fc05784db09aa1fe4295868b00ba17fc152405d821a017409b8b5904260ed202ec05b00b2015c012c9c3042a271a00ac2cb0216008c34b805d00b2015c00a86bd05ae0b34403810d0ebe14ac2b4835f004a11e44ea84ab139d11e609b8ed716b1009602c8057004a274a166c2d70046016402b880909b6043409dc9d3004a0d7c4dc401589e204ec00a81918b9a201200ac4cf17b21ddc38684f700461a5c2e685bd0b8e1fdc40f881508f21c7400a87a8827713c405f80af00b6016402b882d100e04342dd85c51046206479a82a50f6a0a4458b8217138d042e02d805900ae0644278879d0276042c1668806821713dc27884cf07b2016c02c805717b2042c166c10d1632085c4e4413b8aa62c22085c77d0db61ddc386805d00b21fd43d087a5021611f459282cd0f59042e0858b29031a04ea3d2c02300b2015c08089ed038e1e9223ec47d15d51eb60118abb12d60d7455147a180ba016c02c805716322e745028ba3021604a423ec44308f906463ce805900ae064200ac0230a5e1a2c057805b002a3ac43c3809b19ba1f323cdc64516d51d7e3d687c70ff21e6c26a8059021a040455a46358a460b8a29cc1f303b90b4e72b8ae4817b016402b89b8804b016c02c86351641008e06080bf017a02bc02d8057002a008c29c82a10a3607e4169875f0396158c29780250fce17343f286930f6100962f480248ebf015c05780bf0a720a8402d84f30f3a01643e789ad024e085455442d38046005429c805b00ae02bc05f82a10a3607e43ce82d301821f6402c8dc705fa23f43af84fd0f761f843d98e4f0fb91d7e05780bf0a720a8402d80570a361ba4060875f004a1fa23afc057015e02fc29c82a100b613cc3ce80590f9e04d44dc46e9986213e431e8b6a8a7314e43af86050dd202fc05e89b30f3a016402b89f7136a26e2374c7d90f3a06cc29c86051cda11bc374475f8a7218143ce80c10fb2016c02b846f0ace1f3c0d98e6d0f4114e605f80af00b6015c15485ff0a721d7c40a84f31402171c4164a01817e02bc15480c10fca02f402e805b00ae240c27e81cb1e821ea43ebc7cf02e21f5a3afc05b00ae02fc05782a903e6146a29cc5ff00b6015c05f80af0552146c0f987d9052a016c02b80bf015e0aa43ce80bd00b2) (ReplayFast.packedGroup 6 0x31f46dd83689007338422583d51c36200a16bc6010acd0b4e18082d68427232c10982d291972b740948b1e89c318ac2d788cb09c2338431d8b79100523462158d34919718ac29e85ae916f10ac1d6488b96fa2a3c11f8b8c876735f41d9486f988a311c1b2402188720d2c059802090c309ec78b834a8b870b343bf435d86ba170a428c04d059110b634b835f085a20ce226856882830bec4f08140862b190431e8314903f0bfc163477f81d634fa1ccc3990efd1dc617d85091b0a050221cc0c70ee10b5e16b84388b870dac2e183668cff36cc33f85d88b8301fc03d8dfc8aa3203c50242bf8b820afc01943a983d61422175c2eb0f8a07cc0a58d8717620eac2a8439b87360e141d440af938a207c0f580ae8eff1dfc162482d8a461f52413c0451a1920863328d0c8f7f0114164479780da203c7284749873a154215fc1510e920afa1dfc63f0985052e3f683bf0296190c07b477f8c8a208232ac63b0f7d0c2e190830a8b631e5c2d8464f8c9e1952236c02908d90ea61cd83a888fb11f4314ca0d0c51015e0d28056827714cc09d439b8ae20e6a324c6491299120e241877e8bab0cd42ea482383263bf22cec6410b391cd601b8734822f01fc08b446d803611b2222c18d08890f5e09b83d685ef110c17b401380f2004a175c7c505d50efe3e283be8b1b163416445459e2e048a23eca0d0a890e3623e817c87170e341c588608cfb37d4243867c904337cc2a8481f8746206618d83628f1713c440c470183a638d471b46298322275c0fb870089d713dc29986290276271434b81c71d6213ac34588870f15206e24f82ab849e0aaa2e3c5c71295206624385411c1d205606f82589013358c3ef8348868f2a0479483471671137626e8b78900700c400e8c788ff70e8c1ca85508ff323d41b381ad0999130e32284c286470c8c75988b48feb06b40d484c48fd3154416247e585660b1a18ace3b0629074e32e81d28fb307cc74c8f3284b31fa412c470183de0c6a333c0df1c1113ae5ea8eb089c329a42d744d38c0a096412d899b1c1112562b6801f1d9216246e981ff09290056295801487370e6c632449f8092060a23fc47f0ada3a6a24ac39d0fb111ee47b8d4a87830f04176847b092a17a43fa449588f627e429582ed003e15b42fd874f092a3b24275849b0bb112562b6801f0bf61d3c7698ec9093e07fc3ec447b8782200c17685fb0b9a0bb41e084e119de07dc0f787f90ff615b42c4865f0e3a0abc00f8701070e254c1e08e7908f6134c3338a9f092a147449e44e1878217342e8893489a7134c27087e4900f18245e84805818602c415248038b9a16f44bb47f58ba219945ab85bd12591f962e6886e8fb315b41d587d88c33112c2278b5e878311bc1e044eb87562bca1e0c2ed07821f9423284730c023b2400f865f1c3638c42b6804d0c3203242758dd303fe1f62275c47f09d620821e0c2ed07821f92235c47308ca34aa1e0c01f1c3638c4026846b005e0de41e0446b8ada11ac3fa47fb8ade39fa0c2cdef03091fe600f84dd0bae162230ac61514e108161028e831c3d1fde4dc86a18d4220ea30cc65f0c3208042d647f58c022de467e858a8fd7069463347e99c12096a3f3ca2515d204cc5b947e58ba23a423f0c031003a07e23eec031046d1e5e2e385d10f2d1d7e07b875e8fb30c6c2ec47d1867a0cfc06442ed85da1eb623787ac8f973adc5a147c9855e0b74162476586ea1d923e3c6410941127e32f8dd31d86120c1ba849e85db174417647bf8c8216842664173865206cc0b947bb8d121a1c318453d889614f23d6c5c70f59185e2fb86168f6b0adc18c8eb705f11ece0ff8ec286770cec06447ad8b9a25c23abc3290ead1226244867c8217042c48c89148f53049c62647a585da24da3d0c52318f51d0629582e2898f1504263469f8d2a3652314c74116d5187678686288c37071c61b869f0d79111e30d861d01910cbe19788cb065e111c472432f91da0cbc468479d965a28b40968b768f37013418d47978b7a24923bec31b09411dde25281b9090a120c0f881eb00651dd60598d3c8edf3c543194761833a048a062c0b5018a072a02cc05903011d7e0f5831a8ea7096412e80dd05511d260d28e268e83191472e4015802a26ba38bc01511151c3600a89328e0300544ce46db802a206a360c01513450afe00a82be8d3f00543604117802a045a175c01505d50b9600a82e4877f00541df41a1802a0682236c01508d919fe00a8aa08cfb005473342d9802a0b621e0c015078107f600a81fc8ca3005462e4633802a263a05bc015016d17ae00a8ef2800f005400340f3802a03ca2ecc0151d29175e00a8d728bab005476e45c1802a391a2d1c0151d59167600a87408b1b00546aa4577802a163219ac0150669159600a8dfa8aa300547454545802a3a2222fc01508bd149600a8dce8a13005474044ed802a388a1d4c0150751137600a87ca89b7005464d44cf802a376a259c0151b7d124600a8d3a891b005462c447d802a35ba23cc0151abd105e00a8d06876b0054684429f802a0a7a1c2c01517e9032600a80c886b700545f04033802a00ca18dc01517ad0c5600a8bda85eb14bc17142b9865206cc1aa4287871e2142139c09304b909160608d6a83db0e3c448410b8a3e1474448410985ba3c1204fc60b012a097202dc6791246))))) (q (q (q (ReplayFast.packedGroup 6 0xf8c5e643ab87561d221e8c3e907b628a21e6c575105237542f342a581820a9403f88da86cb016404d80b106890d760638df686970d2c1ae896e854b03042ed85d301720a9216bc57b05ad0a9e13e82a686c30ca4440435d8bda17cc4a043578bfa349c14185e086570cac193888c869717bc2f6893e861b067465042d78bf21c4c2f042cd945a0f7c5e742a58af6236c60f861e853f1044693429b829a077e19b8b42810b17c42fa896e802b256400a4023859207c43f44021810a2c8a00acef50d2e0084152802306d60b5c00a86050acd005634b802100460dac21683650382077c65080150fc20b14322863f0c860ac444f834b08720f441448e2880470a9414d830d00460704232829e80471a5c15280230f620b3401082c4859b008414d8015059a1a5c1b382b11b4a15242ad8efe859b0b1447a8299856a0472011c2a50536008c3f0801500420c3434b8367058a191431f82b1186610e459e83568047005401082a505361a5c1b382490532308416180230872191431f86430ff230cc1b08cea854b1a5c010842d10de138c010842d054a1a5c5f382510ace0d9c73d8860854b10b434b8021002a0c34152836506d607240e08ca11cf60b14322863f0c86227c21c835d059a11d21aec697087221bc3f083d1039210e40798e7c854b008473d869706ba008416286430c7e19142168015188a1a5c1b380e703820a94650827d113e170c73e83cc885b008416442eb8f3e0baa1e6ce210fc20f421e2c3cd05fd0d5e14c829b0d2a0a7c1e8835686c33cbc1be8361184e30ca1b0cb3d1b250d5e47a87f9099e133217dc67d1d5d070e329889a804318e40e188b90042070c3bf855b1a2d070e0e182fb0042005421686891ad207dc0f9877f0c5627e46168764838700540a082fb03ba0b040f781f7038607cc01083610efe1ec45bc84650a9a15c41e88dde85f700541cc83010f4a0d5c01080eb05f631140c8844b08ea0a6c3f08c27102634ca1abc02105f600541638d850c7e0acc1ab84c2873327e41d643578c8603ac2258475053618b43158ebb0bc509fe19580871d2501c60388992804318e4010406b943a0854505402180d60d5c0104191946a35345c5406b8602249c42e80218d2e0da4010801513f217ec3a78d7f185a312c4da855518050086035801505f61a5c1b482c102820c040c881eb03e217fc63d827f136a0bac2ff8f170aaa0e646428d7b00410e661e28c15098a364c2ef42eb8aea041a13fc5b11da9064603587e1002a1a5c1b4830104f2312c0c88926849f1f5c2794191832217e417186310a9a184c53f84c4838715b408341bd908607ec43c4107952a122401940bd81de041a035c7e505f602f42b1806a832317e44da40bd8fca0bec00a82c7056a01ac36985571dfd01ae34b88cb0a35008e6988c21069500560118015008a01ac036880f1b0a00640e180e3019623cc1b44023802a02f40c88301004635dc0de827b04fe093c712427f802a064413f8301037a14d46bb827b186e071c0bf81a508bd09fe00a8191060206f429781c70592206c758419184fe00540c881c7186e14bc0de84ff13ca060c4288847073236a20c8c0151caa005413f84ff1d62064431482eb17a9064600a827f09fe14cc0e38eb10d2e050417d88470322012c66c8da91196146c66e8e5e832314cc0c887771c250d061808340868f06e41d6801719b204ec3cd84a084ff1a5c00a8957002a02f435e844d08ea037c75841b98a6614d41d640bd8d3e14bc00ac0150d2a06e405e420f8c261d0c30e8b3c837314ac6ca401584fe06e4180801503de249a0dcc27f002a00c400d8770802b09fc1808015124d01c6038820f068d005600a80bd04fe0e741d581410ee2161c18d8b6b017a127463d4015802a02f429581b8802b09fc18080bd028200540fb892684ff0b2405e8ef5094a01343dd830d0b2e013472f827903f22bdc2fe827f01821a423ddc0bd0bfe367a348cbfb0bcd129605e852b09490c364f0830c8b3309ec1524597873a1fa2252cbe3094908fe5888b15047e298a270c4e10b2e16645e444e1973a16545d240bd92b202f434a8d9509c2008c5da86910f7616c630985b08d2302f42708023176a34c414d87e518fa135c27f88b689c302f434a8d950abe02f434a8d9509c21a441b587bb05f60b04309866310061d3c2d84803809a2342270c0bd0d2a0a6c14c885b05f60c0431584d709fe2eec1608d9509c223b43e589b90cc6200c0fb88d10e9d200e26b84ff1006217a476c4d709fe375476d88b690b702f431580bd0bf2216a42ec5f90acd216e73d82c51bae190c2f1476591b601fc57b80c107363af205ec0bd0eca2ed44934765804602f647680bd1c86249c1abc5fb0acd02f64768e4309fe135c47e87cb13720d5c05e8c1d124e1d3c3b28c1686af21742e6885a817b23b41588e4311fa13fc26b87cb13720d5c51a8f3f009a26341d985fb122a28d479f8337017a10ac6168f2b0d410d5e1ab8317002303ac008405380a6178a3e5c1090f95245634b836891fb39ec4764283850608da476c2d3124e07bc0f9856f0bf61d3c476823701660a0c01385e091db1d3c2fd856f19e2108428248e591b63014029857b183d236e2f185e501020302348c3010d220daa45cc5ff136922de3d288038c56345c45b8a3508960f5445c88029197) (ReplayFast.packedGroup 6 0x156c6c7404180b20054181800b0d1a0904020807104be016e72f852b1b1d01064dd8059008a0054181800b0d1a090412481b9065e0d0c0208279105a01ac642812301620674704805b0e1e136441b406b8cde038471584a509a1010600a800b00b201140dc82490482042c7068121065e0d0c07084d100d6010402d410b8242002c02c8249008a2ee400a8241021620b4197816506860384035802518d6016a070c8570b72216202dcbcd150607b202cc05b0482002c0958015060639641d680e100b2240c25086a5075a005431682070f9a3c34142420786860f4442285b7097104ae4ac80150606002c10487e5040e156c09583b6841301640058241002a361412483ad0371042e005801506061a346c7824102160eb42ad81b98d4a0b32095c62d0a35016602c82c7002a18fc181800b0d1a363c2ad866e821301ac474407184920eb2035c871026e04ac4e54059802a0c0c00580590bf2240a02cc00b00b234e416387e504922ef454382b50242361400a851b18a2384475d8d4900e1016600a830300161a34150400b84820054181800b00d6016402681090fc20ecc0fc81db05d230bc31e85da82130b0402681eb021219b433584770edd04260dc8347074e11dc3348cf880b3002c120806b002a0c0c16382b50c7e19146c281b9185e19b434581b90dd20eb421b8427030601642a988f680d7002c00a83030412011403584a11206158c08482551aa1042648185631aa210cc709406b801601ac00a8f0f060501ae120800b0412011400a827910be04240908bb9002a0a8c2b1802589e601ac0958137004901ae109806a8613031c0b6420981c200541818f0f04110386636806d0f2e361416380b101c214a447d4209802a0a8c1638bbd0a35002e12080150606002c104804d0582016c1d683b319f2182c334842b0d150ba6336866b09360ba2104c24100163ae400a830300b60eb423682070a360a8c085c68f17cd04265dc82a304f2217c090823e80b700543748302801709041ab800b00b60054181866d02161f2c642812102460424197801904f202c40ce8be701321c3c44e410b808a2ee400a810b10be158c184823e83870c5c13d8808821701145dc82a310be158c11f400b86ae34e4005405b8b9e16fc2e48968801709041ab84251b0a0054181866b0cda016c005810b177a0c7c0e1400b9b0a00545f381c307aa0f4c06380b5003a0aa404c800a83870d0c1e885bf1089042e00a84a280b7361400a832f0686016c10482070166030c29d801b005a00c40af83a9012e1c3c0e1405b802a361430884a317ce042c42f85ff09de157428d828d0ee61cac197805b11fe06cc1858bf70bde2242251c2a30a35109600a830309f20d5e120801506061a3c00a830306ae011425084250a5a2f9c022801510be128c2a284d081cf039c154452d808a005413c87e102420f4c0c8885f09a2128c26fc52d18bd128e00a80c51971109625184a70c7a1a1c3374357802a0c0c34782a18cde18fc163424189be180473680150606137c3a782410cd613e461d81f70582092469a4241802a0c0c26f868d0c021d3c3378d8d0c7e18ec0f781f3076e1b941508241084a0d5a150c01502721cfc3008de31d72005412484730f5e0a842b384d1077615ee127861489bf1d3c00a83030dd217ec2b7868f0c3a141460b857b0c250eee127823f106d0b361a182cd101620ac42287bd0f720eec08084df15e918763038be489a326e4268882509b206cc4fa430b913624b446788eb0616248230ac5bf107108fe23284f30f9e087c10a8127138501c60388883106e226444a823f10fd184e227861e8bef2e742218ba2891735d463f825a85770aec24545f583aa06122b2cebf11c90e9e2b283a7094d176e67183b109450e3e4a1838f12a9122e245883088d701fc03d825a83fb11cc0fe846a8bb3012416345b18cca16c468645c3810e1eda1c5c5750bb107f62fc80c3050207f21c4c86310d20e2442b428787160a1a1d4c01b07510efe15783be8af717ec2e1429f8af60a7a24aced30929134e05884d28ba71f2478245c3818e26622d8c01502961eb22cbc30f0a490a161428d628b1b15bc2fd85e70c2a3b6a2b8c1ff05f114d6297817c874b07ec4a743798f720cbc1dd884482970de40a583790f8a0e9441043799b0a07744f9898506f20e9600a83a5072e14221bcc66506060de211bcedb182e08dc0638a7089d711bc00a429793a2243c4e882968557012415544dd89d6005214bc2911165096630280b3052e0a0412c843104b5133e32186da899b08dc6ea87e48987081c5dc8f36847f04340fd823e893b175c26e430b82860c2a1b2c05906ca38f2192c49d111a0c9447344a58336058a250c6a5032112761948321111112262fb85f1128111964d68ac913d604a4583412d825a2a9a1bcc56f0bf626142c682c306ee0de431f89de83fb07f42f1436580960d9222fc6130aea38ca1b0c9ef02522c2a195c32b11660cac1b04139990a36640d48318826304c409c812f139504c64f78131161510e649d851d128910b66c98cb10bc10f7e5768a2702662dd2049c09300650f764af887d021a238a042c085118a17b446142d780620b5a0f6c89303da225a1e8c3d1144e0f945e543d187d60f74514428790a60a1c42b42a58afa0a92166c3df07a20b321efcbcb144e)) (q (ReplayFast.packedGroup 6 0x3ee1fd84a915b204d41cc80fb096e12ec5d18b19032e3a9c61186ad006a0ffc5024399884206641ab40fb87be0f641bb8451184e364c60e81f50842276c2ba80fb004e38c41cc43df87b2108460e8acb09950f4e2b18ba0877b2b640778171007604d46698ecc83332e7422481f503320ef450284010a9e11d45d18073151e010c04d899b16390ef60cc8b9d15b204d40fa805f01a60f4c35386ad0e5a1bc41ef816902e22a3c76f8f3f150e142c5cd8789174617dc1b780c7077a2c6425481a31a9636ac328822f1c2d0f7e09a854f13c62e8a1e9c0d315b200dc5ce813507ca018a0cccb9d03622b6409a8b4d01e205ac0c383d3140a00dc06983df0dde1bb435586e100c6051c0cc878887bf06c45ce83d3140a034c56c8b4d030e05ac09a81b687a72d340fa854f1746156c0a28a8f008605f404c422395b205ac07881351742088c6678a05060f0bdc5cd427b83ea19442248ad90dc6330c1e98b9509b609ec18343d3830e04d406b81b6851304d413e8289172a03445cc42f786ee011c1fe8a2084472b640b780d3136e0f5c5d18b9b1dca2fec5ce850107c614fa0b7c18715b203c458c816f140a034c39a83d70dc62e6c0a381998a022fea0b7cb1915b203c409a8bfd1736333c36286cf1a2a1b9c5ce84a91321034606b8cac80e711240408ad903ea00ec0b78b670ac6066c386826100e602840cc819717322c6414080f3092203d45c68b95047a0344044816902be1f4436940d1971a2e8435a86b118c21be43b48b9b06ee2fec2108d891db636bc40b8b7c80e72e840398449010207d411180cd01a228145ca800709b60bdc5cd837717f610846c48edb1215088e255844300aa318c34e8c610a021da45fd8b9a82df01cc221805515b204d40fa818d019e05c434c81b704c21bbc3288c5b03462c642588ea6828b2b6401d80730886015409a80f1032605bc1e88ba10ac62d9c06781450d6e1a64376823904c21b840a38cc30a020c141118b0f0fba2e321e8cad901e2110c09a84ab104614045fd8b9b079f1da47228cce807300e44ec43bf9e7e2a3a1ddcbfd14090ede1f7844b0daa3a8c23a43b397fa2e6a1d3c035019a32021d0c72d0d9e0ef40078110873f12a425683cf08ae2e8a1cdc13510bd0d967a484e6865f0f8c25782cd994e00d209ac32f140a0b3409a83578ac62d9a197cd39026a2d9c2ab8ba317422ff45cd806d07ee2e743b4872f0e4a32cc56c8ecf16f90b365d0813715b104d61668a0515b204d418fcba1080201b60fa806c862b14fc5a6430b82e21bd476643099d722e6a174c313171907d60758b9501ca07d2173c54f17450b360998ad8856b0b9c71a42b38d1a15aa150c155045e0a8213bc6570cba13fa04fc0951d4618240f98807013e2a6c2c78277073e00546e242a98be202b47258bea854324a45e942859312132212fc15d0735070e15881c284bb010c3c3855484ab142c780407780ee344a128c5031045084e0f9814a841f0bf400542058d1a196c10287b48413191431e857082b30f0449b40c381021804224856f0e9e2ed40618a7106ee11bc34984730a0a1cfc559865102b20e120ecc015060503ee32381d901f617aa061c0810ade030c349873f08f1030e224874f14e2142c27a80c30c4e1ec2103c207043e085c5cb42079432085450340c381861d3c5da804d06ee15bc30085e309da07cc6ea420380aa01e421e8c62825f04bc1048213043608546388b7f05c2080a097cd390412084c1288c29025e0b841078211040d094669c8bb7026a2b82120c2111709082669c812f016208241df8c71058d0826109820906060fdc00a421395ce04d469c8bc2841f2eac09a8ada841334e4347866f1b8e196c058812e840f2e2409a8ad284072b4c0938b12825f080c093812f15dd080e5588135165907b65b6821516d1077e34282a300d6136c12e41b98a6636241a98573090a0d920cfc04d07422bda0abc15703bd04c61e58af6825715bc301871d0c0e11742ef410b8cb219d2063c6cf0e5a12c4221880d0f4502c60908123003202c460740b38166031c41e406b818601aa070c9b9104a038437f8135137d03864128855134d031e14a828f107d03160628295052222c2062c8bb051e2412059c291051e2132038c1310f3901ae05882a880b70944151405980b2286410e8b848017016c16080150606002c32b853d00160054181865700b60b0418a85a480b7002c02d85cb103d016e163805b0016005418182b30cda01ac038801509be0a8c28d8775040501c600a830300b619b42ad89e880d7190c107405b802a0c0c0058657185d016610d821f13fd01161518dc501d60c22020c0c71925002e00f800b05ea016402d80410f9601145dc800b049201ac33385630ab6345c11f857a80d70904005805900b601043e582c100d600541248071008a2ee42ad8d17077501c63c68e090166202202dc059002a0c0c005868d048201c412f805b137601c60058241002a0c0c03883ad0856394a038c059008a128402c80410f960114120801500d61344070406b808201641608015018a14ec0cf80e90e19010602c82c10016090400a8303008219ac035804d06f633e412f83b080d713e418f8045002a081c346807100d609e2038c0150ac60d0c124832f008a2ee4090806b1c1a217c1ef823f03da31440af870e80d7) (q (ReplayFast.packedGroup 6 0x33c06b8a8f172a010c3c380670e461cb436b8b9d07ee301c2a68b7d0b22129c3e0406780462e7c1b88ad9092600fc1c983910b02106c1558b7c801b008c5cf8079031609d401c8a0506e22b64249803f026a318c35d8b2f0d921c9c37d86eb0722106c20e8a8f00862c7406c8169047203446678b95001a37844de8b8c8073013c1f480d3189200e2004c2e717422e8c0118b9f15b207d40d6844d09662e340048b9b007e124c1b88067140a013c1f480d300721a9c35486ab0e421c941c8841d151e01ec20b8ba500ee336c0c381890a022d3458c816701ea1f44694406795b20b9c5d080091736124c5d18023173e04d40fa8067174a2ccc20b8a8f00fa1074542807581e22d32033cad900122e6c01f8ba3035a07d422684b3171a0b9c0d88023173e09bc03383b500fa01ec5a6817b0f4e2a3c3c8841d0f01019e5ca8b8d04de008c3068ba117360f9c3118067173a0fdc106893480cf1b5c2ca860e80130eec1738ba107da034c56c8037174606b40fa844d09660b9c5d089d90d521acc0338a8f02e20224004888a80cf1aa437b86a70df22b6401b81ad03ea11342598b8d026a01ec5ea8f3f082e08e40b48ba5137a00340814027819e034c2a88a8e8047009c01183f500ce12dc5d1402381062a3c03a8b6715b205c40118b9b007e009c09a8199083634e45028789074d019e03a8b67031a020c5478ad9019e009c09a8067095212ec1858b188143281404ec3d9101d020e211808281372c744cd80d8810701d45b38027089206641be83f51b26309c4098f4680eb158c0134067804e101460e80670289011e3d184b10db21cdc6804023804e008c54780fb07be0e62013c047151e009c021809b00ea2e6c21483f307e101d604e816901360df42288083169a01d45d1819315b203c40238a8f174204d466786c50dbe051c2808423083102760238a8f004e010c0fa809c8137011c5478027008607d404d809d8846026204dc07517462e845ce8ad901062d340788047151e04d40b483cf00462e6a013c0751746020c5a68047151e2e842028a05004e03545ca8423047a0aac5ce83e3013605a41e8409b89562b6409a8f3f0b622e6c24983650ed101d60238a8f0846114c56c8083169a03c40238a8f174204d40fa80a5173601d404e809b01b205a400e8a05199e0f5c20c86c501421404673407595b202945cd803f08a6020c5a680f100ea011c5478ba1026a07d411c80cd003a010c0248419140a2df4280804f07d214fc5b381a104c208ac5c681d1044e1bf4355869b00c60dbc11e8b9c819b02945cd8083008e2a3c0fa809902d203345b38179029d033656c8ba101062d340788135199e1b2406681ab02dd053e0be855913d102960238023151d020e0238a8f080a07d42118083174602940b48b1d150e281401380d316ce17fc2b340a5844614340fa8047151e020c5d18423174202940a7819b163a3cfc5b38a05081a2e6a052c2230a0e36240fa8047151e108c5d08ad90ca202945438f3f1c122e6c2d88493114217fc6c540a5844607d40238a8f01062e8c2118ba1010210140ba815316ce063405281cd140a034c01341cd84c2010c06c8033047208ac0e68995171a089c4258288814b2b6409a836d06ee0df45cd8b9d09260f6c25580a4844707d40238a8f01062e8c211844917422b6409a8a75099610645cd8b9d06da124c1ed84688107108c12a801d013617fc2aa404797422b64041803b008e2d9c0678171054e2e8c1118b4d0a162fec5cd849304f61ea458c427b9aa23b82111c04716ce0a9c5d18ad902e22e84078818702de06ac06686c90a8e088c5cd86ed17f61b844fe40cd8dde09ea023c405008e033405ec5571745011e023806d87ee01b2023c307173a2e8417b804716320f6c05e404797422b6409a81f5033a01a400c8047023e2e6c6c187c285ef2e745d08ad9026a0f6417b8b9b092602f458c8557174612ac3b4872f0e661bdc3ac8d1109ce2d341e08c84817b2e7456c8493007604d42578315152602a405e43158926118a153c405019a2b6401d8ba1026a07d4067818d02e233ec0db841b05ee1bbc5cd8c610ed22e741fb82a6819b28140668026854f1144265863508e908f6211823d07ee281406a8b950556200211ec423099618d47a3406783ea0fd460e856316ce034c0678a05151e010c033414587ea0fdc013c027173d01ce56c819d03460c545b3402797422b645028135004e119c2108f2717360fa42498852804f28140fa82a717f6362411e802709c620041f782ab173a2a3c039814516990a9e5d08ad9006e04d45cd89bb07d2124c03186a70d5a1cb43ac876909ca13a45ce84a906fa3384237874f0b9a171a11ec46f0bf214141d685851001075e6538062801300241dd405d885614ac1d6400995b200ec09a83a7006a1db420d86a70d521ab439686f70de208f4004800f99ca2d32004cb950472013400f8ad9026a075c02e8ba51db61b545ce800906da003c3cc881680bb04d40fa844f0c5609f4153870d069a01745b341d7972a08e40268ad9026a2bdc0eb85870b0a040c56c80ed01de168c58c85e10346001a11ec239009a2b6401d8135047a2e3457b81d71cf6161c2c28103050603b42d185e087e30ddc50d84ca87bf0fc460e41e595b204d425484bb1e962c62011c1f5085202041bb802303c9) (ReplayFast.packedGroup 6 0x112c02f84751cda026202fc43302da3642027c41d151100e60698550801b2e840048b9b00462e7c56c8493000a013c5a6806f00f210fc0c6801300722814006805f0a0237242b983e7026a214a037c023173e01e40048b9b000a10fc0c680130072281456c849306e204d41ec83f708d22e7202fc023173e01e40048b9b000a10fc0c68013174200e45028ad9092604d4039875500de0f6402f84e480df2e84039875515b2008c5cf800500122e6c0278b4d00f210fc0c68013007228142498371026a07d40068077088a13943ae83db0e762e74204844b083610740374077834614dc01184a9095636ac5ce844b19c20f541bf8db31c0611ec0ca407380462e7c03c80091736001421f818d002600e4502837103ea1cb4390875b0ed210242228b9d0836107402f844b00df11d404d8a8e809f03c40b585030a8e340c3b14013800a07d400984a9009e281402f8067158a2e72033c00509560c7a02fc3f708022e742558ba0809f028c1308ad900122e6c01f8023173e001421f8135009e017c1ec80630d4e01cc5ce8b71018e2c640378067172a007c00384e080e70f6456c81f507ea112c5d0877b003e2c6403380c880bf00245cd83eb0012017c03e801309522e6c0028073173a112c67083d506fe078413b856103c219c427f4073826a2b6401f80a300c61a9c1308023173e10fc1dc8b71018e164c58c806f172a1384315861280cf008c5cf81a31dde01ca009c0a315b200245cd803f00462e7c09a80671632004c502807700fa020c5ce878903ad020e25d83eb123d01f65028b9b15b204d45d0849307d226ec429407795b200245cd803f00462e7c002843f026a0f6403186a70d5a1cb43ac8d01173a0fd46dc8ba08027008c5cf800917360dc40028ad9026a004c1ec83f708022e744d08ba08027019c58c80050a6e008c56c801301da03c45a681a30106059c6a58e87023d004e0338b1900de2e546038b7d014e028c0048b9b000a06340118b9f15b204d40fa8077171a09b413781d117322e940098cc50de201f403d8f29036d01de0338b1900de2e541308009173600140118b9f15b204d403f8077174a09d45cc81a90ed62e7404483cf17422cc4547841d0116357436b408995b205a40b88767151d01de0118b9f000a10fc56c800703462d340b5825080df07d4133826304d22e645c68ba500fe3312033c00917362b640028ecd009e28141de8a8f101e2b640778023173e10fc09a83d907ee011c5ce404f98461ab40518009173604d46434009800a2b6409a800900ee2c640338ecd18b61bbc02780a30a95013e00280771632019c56c80ef009e0f640118b9f087e063403c81350e62299c0698b9500de2812033c4a90962019a041c07d03ea0984064844f174a09d413782e9173101de0278bfd140a0fb41f28ba1173a12ec534406794d22e72027c009077600140c68ad9026a00dc06980631a321ab201dc4a914d1002656c816902e20efa002c023173e2b645d182e71742001421e8b9d001200ec502803713b21a9c367804f17360fbc674837516320e7c766404f97460b9c0118b9f000a11045d2800917422b6401d8a05006e276435686f10d521c9435386f9015210ec0fa849306e20e4420d841d080e2a3c29f807b169a069c38b80c9000e2e341448b9502d236bc7048b7c80772e8c1738023173e001421e8b9d00122e8456c83f717fa2e6c249800d035613046798ce1182600bc545891b07820492006cad91742124c0118b9f026a2c64077880f00ce2a3a004cba107da28145fe83e7173500161738ba1000a0fb450283b305ce2e841f38005800a2e940048b9903160b9c5d08ba300462e7c03c8ad903ea00ec502803701a6276402786a90d5a099c13686b30de22e5438b800d034e2a3c5a6824b02d60f5c5ea8b9a807700145d2800917320b9c5d08ba300462e7c56c81f500ee020c01d826704da2e5438b8c29034e2df45a680f102d62ff45cd858106e2151c1c987150d99020e1738ba300aa2e740288b1909822e8456c8ee507ee33845cd8a8b09261f6a03bcba3019e035c547825d172900ee5d18005174a116c0048b990316008c5cf807915b204d40fa86bb0e721acc375800d151e01ec01d816b169a069c064827d172a0d3c0dd403b8316008c5cf8079026a1a62006c18b15b204d40b88d2101a206d411c8b95069a1e0a002c0091732062c1738ba100462e7c03c8ad904ea00145cd800d151e00ec06780830776013e027807681072b640068a8f02e2033c0028b9b00122e6413a818b05ce2e845d18023173e01e41ec8083140a013c1f18c63173a1cd46748b1881070f640028308801b00145cd82e717420034050804b03ea0f8c5ce8f3f085e0eda006c009173209d40c582e71742008c5cf807915b20034502804f006e034c03bcc4913b100360028b9b174607d42268bd507fa05b42aa400580122e6413a818b05ce2e840118b9f00f22b6409a8387092600e4502800d00a2001402a8b19173a019c547809d00ee106c58e857307ee1f6a03bc023173e0dc456c803f026a0e4439187290e421b2c20481050a0205a40b58dc91699019e20e8a84801b008c5cf807905ce2e840048b99031609d401c8a0515b2003404e8a8f019e10747a186ba801b008c5cf807905ce2e840048b99031609d401c8a0515b2124c1c38ba3001a)))) (q (q (ReplayFast.packedGroup 6 0x1f4403780951906256407a809785ba03ba04ac2c70796157c0bd406f803206943f58eaf02be14a406a81830aae158c40e401b855e1764670801b034a112c00a81490fa234cc17e82af00de10c42118d0d05f600b403980951a86058a039c1070ada07e200dc2fd002a338400d8149057600cc0248d0c8037006c0378431198201cc0be809681d3034c6708d3305fa0abc07880e901eb15d425a40e981d2256407640f1897e15d474d40ef85fa03b607083c110f9034e5b08d3319c2034c00a88f081a70abc17980d305e10396208812a81b713e41a04067839e259c033806912c616e401c896081af03dc18d406792ca019c60585cf1245019e03385bb12c5035632085ac81a712fc13240d198e20b22067cc37038e1a5c00a829b08e2118419a85d506d1033635e84f10029031e38c87fe8157193467b406980ce0aca01bc08d01220254150814d02a208bc3ca8037015601a42b240c3856216a205ec339067502be03f8081017202ec6fc40ab806217fc2be822d0153178c44285e6814f193c4af40a5814a16e42dd8874814b21cc2e28876814726ac10889a881431d8476385688077201401d409d807224d204dcb2102522872032c2fd1cd20192045c1f3058502261948c8b0571020e58689f102522b3a03ec68902ed01e671f85d680db11fc03640458c5a011203bcef509b901d62bc87b280e700a41d4406d8cbe1252034c5750549019e17e8e6b00cb371c0054063872e1fc202fc4130bfa0f3429382e504be145202bc0411e310156261801280a30bf432d82af10a233e2027c1e713e5012e1418236808f12046bf403f802a343201eceb50b1500e634984df041600f43008693130a11cc2b78589176a1cfc23787ab00720b8c29785230a56156c2af84351d560ebc0238cb5007e012c02781fd100e2d0c16b404f81c2135c350404b8d2619bc32d800a807f2ed465a8de7001615bc3008589185a0594087858d00ae38b410284d7078200fa023c03d08de18042b7858905c614ac7168c2d1afe148c2c686931d56156c297873f0f5600e433b80471b92059402b810f03c6198c0c282ee808f1a4c300803d08e60b8c2ad856f0f1e11bc33b85890a5e10d42af852b0f5600e41ea806909ae1e9c51287e7178e0f9441b403f919222ac4a18087133e085c548403d88de00f4300856f0b121a4c6d08504807b18ac60b403b866e0da201cc46f007230ec0f98e9d0ade26142bb80150686030a01cc4eb1b0a07bc4c282b10ade07dc08385770c0216242378039085a2d0c6cc89b50fe900e630086930d16148c7368dc90ade14ac2c48c2d085a05840d389b5098900de2238ed8806b13dc057402797c60d8a011c50d17b9004e0fd80048007000c0e1400f8122096a006c6851c7216641b3400981ca01940ee4007874a234a002c009000e00141f78b9a800b001c1ec800f140a00145b38135043a2df400686a9006a2a3c2718cc10555003656c800d1742124c09a800f140a008c5cf8371000e00dc1ec821d16fa00145b381f50e4a1bdc1c8841b083a2a3c704816902ea01d466740078736001c5cd800f140a00145b383e907a5001e004803b001e2814004800516ce07d40038b1900262a3c01383ed07a5009e56c80ef003e003c5028135006a1a9c36781111e7a065c5cc8ba3076a138a009c42f009601ba003c0091802112c00f8375001e00145b3819d0026001c27140138aea38a2007c06d001300145b38023173e2b6409a8b9d087a0024009802702d2003c5fe8b9b1a722e842b984931526219c397810b0dee21ac66783c111a9003e0028b67173a281401c8ad9006e009c0b4801300462e7c5ce8373000a2d9c09a82cd08b22a3c37b8175001d009e0048027000a0c345b34027800a2d9c0fa8009033a3bd40e54013895200145b3800918a63352004cb9d1632004c00484af063d00260048023173e2e741b9843d007a009c368403d80462e7c5ce8b19001200fc77383d906e610f40098ad901de015403c813503ea044c3738f3d05962d345cc8cb516fa00f4205873d0d3607445ae8b8c807f008c5cf8373087a1cbc013c73b0815004e58c8b9d00462e7c56c8135140a00dc009803f004e3b9a01fca05173a00145b3803987c60f4a009cb19173a12c42578ba3174200142a98b6680132b6458c80ef00462e7c5ce843d000a2d9c09a841b00122e6c20e8a8f00261e2402380bc804f1ccc39b8c230d5e100c753401395b203bc0118b9f087a00145b3813500862c7406d8c1902d22d345d0818f07b612bc66783a10d89002658c8b9d000a2d9c0048a8f0aae2e8c0cb800516ce004c5028c0d174212bc56c8023173e04d475386d90e6e0f84773401380462e7c09a800d065e2e82006c00506ad002658c8023173e2e7421e800516ce2b6409a8f3f02ea2d340c78009172a2ff4502803701aa0f4c1f184af00c60e84353400980961e1c2b34005800a06340118b9f15b204d40048b9b007e004c006802707b210041fa8a05173a034c03186ab0405009e0048b9b000a06340118b9f15b204d4013804f151d009e006800900722e740138b310f1100e6006801300462e7c002843f031a01e40fa805f0976079458c8c2300a200e4055402780262b640048b9b007e00140c68023173e04d4013820318c21aac0318ee700ce281202fcce1003a112c02f89b480df) (q (ReplayFast.packedGroup 6 0x1b20bcc3e900d90186030806c82ef172403641758b9e01b20b8c5010689019e288806682df144c033416d882a019a0b5c54300cd05a62a0806682bb0574033415582aa019a0b3c48f00cd0596294806682c7121c03340978bd2025a03dc32105a101be03d806e80ef036c03b41618afe0a1a0afc67b0d8d04b600b811a814704040ab400b825a03240518467002a005c0058072814727e4051412d81de148407c40a381de147c07840038006359202bc77300ae04cc09389c10422270a02bc0a3043a04b2001c00302be181473686930faa09645f3859700ad057e001869317ce08bc269400382be0cfc14e84eb0006396a0afc6051cda1f5412c84eb06920adc292401f803e055a02ac2b902ad00ce0198054817700cc05d4159806625ca046c033011901ce0198072803700cc00d4157806621f2053c033014d054e0198978829f00cc1c7414b80660c920a4c0330655051e0198488828b00cc1a5413b806610e2042c033010904d601983dc826300cc4cb412b80660a5a08fc0331021046e0198e96823300cc41a41138066243a088c0331271043e0198900821700cc4a0410780662202082c0331189040e01988b281fb00cc48940fb806625ea07cc033128503de01988f881eb00cc4af40f180662552077c033115503b6019895081d300cc47140d580662322054c3131bd9018e15b8646809704c41634047851e2332019c03305da16f42e6803912ed00ce01982ec807b191c22a810f0706043c1178b828067011c38e85fb0aea018c01e80a90fe2084c0a5804b0466261406a81ef006619941e080e902ae0d6a075c0eb09b503a64c285fb00c60c0c3f4403d8782199428085fb0f4213bc181803c81af1c040ea81d281ab07dc0a540d38f16019a04bca0d09ee025a068c4fd06810156165805512f1032623380b681770c9c724808504921c2205ccc390e9502de00a80171ce1027607c8066812f15cc09d835303720d1c3fd875e812b385c3a9408d813e25cc4cd85c512f50226233801680ff07ac3f2405f9cd6256a025c5fb0ade012a023c5d100d900f6033807f1e6a15bc2fd803d130a017c0238ec90fd1017e5da898500bd011e343856f0bf6011c3f785550a1d01fe61f856f0bf601fc24b808880ff17ec15a807e811329e42fd856f01a2138c34b88ae80a339ac028404b8152012c1188dd48103005c005405d8cb639a2016c57d005a08d415e805d01f237fa03fcf0d1e7101ce43e806d002e1efc0308e970686287a036c06d00e501d66e3820e80db01440364073926201cc01c85bb126901ce2dc892a80df02340488d67056e1f446bd845502a20302036c7a5126e173404e405d857a24ba02bc81504b501463478dc7041e15aa026c5e9002d00fe23780168057231c1488295116900a64168066802f390400b8158803f17b432582950111006e0f48972802f007c4da801b002e00ac2fd8c3f05fa007c014854f007e189449340298c7a1984014403f8b5e16ac17086410caa00a60f084fe803f30fc17e8015104e005c00d8190802f007c015801b0cbe005c61f82e11555007e01580510036197c00b82af058a0b84761802900ba1f1c00f40298056006c00b82af00a2197c1bd82c505c23b0c014803f009a0f0c1d840298c820abc01440518cbe0abc17e80511826126c685864680573904015402999ae0b1a00bc9f3187e0bf400b865f0055005e15780170b0a191c00b81ef002a01b40a48eb9187e00a417e80570b0e16746bf80b709fe135c07e842b085e06042b387f680db00a400b85870b0a0abc2fa82f880af07bc2c2804d055e0e7402b82f91bce02e418d82d880af07bc15781490636191a00bc04d055e0dec1d88421055e01341bd83b1002e07e457b81db1a4d005e1578dd1009a0dec1d88531002e07ac30589b50ef900a602682af00ae33e402b801b0052013403a81f88053015c00b804d055e07ac3b782af01ae120c1c54017809a0054014801703f214c43058c0908d618bc2e040578b0e01b42c2801b1d8608042d5858700ae01fc04080bb0072341202bc585003616ac0f782af0c6630b42c2801b1d86080461f82db03e6161c1578db101fa2d0c30c842b08422fbc2d98d0480570f042df8978803f00546e88d0c8037006c1c0837f003a00bc0158031055e1b0433f86a480370abc6708d330036015c00f820101e23cea02bc2af097612d42d08f3a803f01cc67080d31a6603a4225801b00ae01bc5b082af0d0a1a2400f80c90236152479d84c7182a15a42d3870d168613345d7407381d2112c039801f019101ce0698ce11a6603a4225801b055e046c79d8265097a01cc2b381ae80e70bf44ac870d01d901be22582fd055e00540b6846b0192046c79d81ff0b42041c0f88d0c80af007c00a8d3316c2015c70582a30402204a02bc01b1a66338407482af00ae3a6c73f84bf041203dc0194057802a01146998ce108960abc2bc85a11e76046408d8033091a136c0f8827300ad006e074844b002a05243e880d31a663384157801b00de02540d2809701aa01cc01685790fe63aba06ac01502da122a04bc01501a60bf4686409581a603a400d844b002a05243e88ce1012a0aec479855f0301025603780d301d200540a482dd1a66256467082af1906133c25a809680df005406980e9055e112c00d8b6119c234cc16d82dd0292) (ReplayFast.packedGroup 6 0x19cc27e83ad004e2efa00cc001001e107c13c8121002e00160008bb3016601a45dc82150009005e0108cb304e1003e000868f001e13f42cd400f800201440008017184200541a18959083e1a9410c8959002e00541bc882b00c2288a006c00100ea39ea005c9030001000e7208001801e27e400180010f8a17a429c83ab0102022a000c0030072003c00185e9009a000409582a3016e0c0c006859e8007006c237801d0016006400180d48033007411c8018803b012c007801b0016025a00dc9270e82003a00cc0190017119c12489268007006c000800301de00040a5814502b2192c00581310d061c7c0ab80010366047c1aa401b800203f200cc00102b2192c09582a301de03e40418018801b04b4000c00f002a046401a800f00ee03bc00a846701f2003454380d5010e0002007c00f0036007400a801f01aa03c414885bb0b8a054c0ac871d01f200340ab8ef501d200a405380f5026a2cec26a874d0e8e1d4438187070dba04f410e821704fe0b5407782ad006100a606b8bb4803f003c31c80f10a3a03e200ec01d1e6a05642e2801a803b006c31080bc803703ec275800f803603ec078801d01de03f4326801d0016006c01680a30052003c00f82a3025600bc4c186a2805f0cb45a1813f003a002c07a803b02ad00a601681310eae1c6414a8054803b00cc01e80fd005a03c407c802f01aa0a4c05d852f003a04c4055871f0e0a1ffc0d880291912091a014c04f005100f604480288067006c07d4029805200c600e80f6805300a407e402f8b8a1f640ac402981d200a401782ad06420c1408d801b02ae0c0c019811101a2145c018403382ae006c28e851901da0a54018c073006602e4069813a805f0c141a1811b003600b4181898b023e1322014c3050686046c00d802d0052023409582a3050900a600d8029013e119c4934029803604ac078851700f604540a982210aea027200dc01b000603dc01f8029003600e43248003005a046c017800b029603a40a180ee805f266c00d40298052006e12482f502920354077803901f2021c07e828f01e200b40ac801b029e170c2c187050c6e02aa016c02f005a03e407d85f300720562017c249005d007e007801e805f03ec016c5ed02b21f6431080428047071444340198c2e00c470689868007000c007c019131a08bc7388e171ace0adc6bd8e010bfe28f4007802d05be01046fc802300c615d44ba402d987e39c200cce71187e39c415b8d7b045e385c2ff80af001e00b400c802f02ba00f404c80b5015100f62ff80af1ce2359c117808f0fa2103c22785e4805b08bc007803d005a0a7c049403d856e08bc6b382df0bfe00f40608049012900ee0b98710806f0a6409c401f80a603ec00f85bb02a5007e158801f0ada177454a8163006e0ac42fd8225046a0baa00fc053010a27e43248159056219744f08575152a191c0b1867900f200dc1108233003e00ec1ad401f80160524095806f015a041c00f8102815b002c0a481e917d500de158803680f3014c493406f820a090c089405380a6117c05b405382a600e42dc8158806f1f7c78d831c8063021c151812b12fa185a00ec01d0bf6012a00ec8471cda39c415b801d06320cb41998037017e03c428b864d0cf202b4037401d806e02fc07885170c9a19e4029804b00de054403c80c90062007400b8397093a3bd42c781e701fa0c9c72480e5028d01e60a882b700a601e402540c982a20adc029804b070a0b1a05fc53300a6012c1588e3f0c5211f402685e9073a07bc00a82be815b03ec05680fc81770c9c07e404b819e02fc2fe80f90096146433c806f00360564325800f017603f205fc0bf019203e205fc0370a3239b407d806f108e03f414983270cf20564325801b0551012e297800f02aa0ac4025831c815312646fc406f801e0352033c293063a0c64110832d06a100de0aa803700a7211c379403782ca1a2c01b80530c8a0c6418e82810719014e0b2815b00cd00de0b5816d0199003e4cd88490a5e1bcc05f814d02a2359405483110bfe00dc007833d00de2634073849f0182014c32f80c90079003e2ff86f31b821e1400740378bfe1bcc01b826a817f2d0c05f82b71af502fe4248535038a03643798d9906ba190c18780f3017d03660df833f0a5e05fc1588849063a0934737400f801e0912068c10b052a043a066c15502ca05ba05ec7d912e9020e00d80d480771a5c0e0803a808703542f880fa804f05841c4400d804e005406880f1002a03440068157020203ba006c4eb0d2e071c2978eb1001a0c0429781c700863ac442488470866384c63680cd17aa05f475b8157010607740ac4083810602f409389f10b02279a05ec9c10b022732041c1330252020c2c08b028087153c0e38697017a0da475881c70a5e05f40d386971066211c3c380430032037c1a08c3702ae1754070817102d23ada05eceb101be1a5c29781c710660d040be81a7109230dc05e833501b6119c06c8d91003205c40b4812501c2055a06dc61b06820762013c4eb004d00361b5868b01ba094c006402781b627e42958697002a3bd44e284f70bd20284013815717fa050407081c90382057c223897482bf07041af8359002a05044e283a3072a206401a850903aa067c145835a8287050c0af418192ea39a432d818111ba171446b41818b7616e446c406d87c6))) (q (ReplayFast.packedGroup 6 0x5c0848a2d0ec204cc5bb4017801204bc65b8b768027000c00b40118006009c01d400b8002000c00e829500160044022801b001e00640098d85004716ec03a40138036003c00c80450006024c65985bb02ea01d4040804d0025003e00d8003001e00ec02a808f05623614040802280370114001809517720b1a00cc207172e32cc1204011803a0a540058011052a000c00c8465190a14d200ccc6d1aa1004600e829500160004003810100060044049801900420204638823e803300ec03c8b6d026604bc50c40118006361401d807916da04bc02c400b8002001c08080330fb2002c00885c5114d005602f81228023000c019807f18fa01ac016802f0022006400a400b8066000c000800b003500760018001003a00ac01c8025051a00cc00a800b80be00143b080470c7e002c163401580060004019807f18fa01ac01d8da7005a00bc15588ef06c2049c0998014805f000c02b87ed023900b6035804118da038c6148089005a05ea012c003007200ec0178037004a081a01bc003007a0b1c02c809505fe31b44ac808b0792032c01b403d800600c60288bb8805f000c01c803b008a00bc02c8bb9040d00be65982c70c7e0012015c01d0053000c00682b10042361404080110045009609781ec804701340128c6d1966354200ec001000e04044544011800600440424007800e007c01e829512a5001e00f80290002017c00280470c7e007416380070017002c297802300b632540094029803e0004019808700ca017c002804d0c7e00740098c6d005232dc6a84029803e001a00ec01f0092000c050852f000d004e04d813716c9002600f803d09aa00fa000c02900120004009805f003a16ec4b640298b8a004a004c00900a60032004c01302ea004c000805f00a20074014801f0b8a16ec00484d5129100a6000805f003a013402880030076004c57780750b6a01da00cc0030b8a16ec03b8f3500e9004e00080030062004c1588021010200641968317045200a40378d85196601f41a78aad0d7e2b5a014c00100260ac400c832d062e08a4010806109e50066009800300420064279804100d603ac04240198562000c00c802780aa009a00cc001062e04bc114806f0139004e001803b0072004c0018039007600643a28c2915b60844569401980d60194000801900c6006a00cc003007200ec02f804d024601c2000c02b00be00bc019800100320144026818100520262017c00100ca00cc02f804d00a600ac0c080090053043401484d515c900a600f803300062ab42e9809700da2b82004c5bb005100060328001001201442dd802e801301ec0008033000600ac004803b15c216ec02980748013007c02f8021012e2ab454c809f128e260c02e88a500ce079c004851a80cf193415882a900ce145c0aa409f80be025c556810d00a616ec46f407b803e017c01980030d020c9c45e802b153201ec46084d51676008404b8751162e1b7410b813c8027004c097809d95c22b3410d8cb315a5004e0098ae080731f4c018400180062384000805f0032007c02f804d0066008404b8099021a00e426a89528133017c4ae40399642085458f40018062019400087d3003e01940008033007600e40438ae0807301940268001006600ec5778ae1051e00e2032c05f0031012e0b380fe803f27e400c8363009218f400f804a807300e426a805f117d00160328004812f1f2c0024095977a0012023c0470009024e1608004801f000c007409184762102022c5630089022e00182ff078a0f1c00c4045808a0124025407d98e21f8a02ec5f103661d5c06340178352005c01d402d808200cc26d807d0059013e035808a800f001c451403787f2013a00bc017006d000602e800080a30144000408f802e320a032c0650001023600b80b28117005c6e04089802e077a02dc01700b5010600b8040810f005c062406b802e01aa042c0170385020e00b835c8103005c09c407b802e0c8a03cc017101501de00b84b880eb005c4224073802e20aa037c017168101b600b87bc80d31e4c00040639e1e0002030c0171b89017e6e3800080ab005c73a40539cd60002027cc1b0001013627e8000809719bc00040498d1e0002023c66b0001011632b80008087005c447403f802e242201ec017120d00ee00b8342806b005c4274033802e0a8a018c017122100be00b890c8057005c015402d88ee060c34580911b5100a60008dc700bd006e00b801a804f32546c24021802e000c061401f800227e427d801981020012003c0170002000c46980190952241c1948005010221b473581b3021a001c00f82cf0e161c6c3bc846f12a5007e00b8001000a020473580070ffa0cb43de8b4301861f2c582853b03360d6a00ec0010c121a3c002808103e613f46c6401b8a76039a00cc0011b8e251a00ac12f1395004e10f89b0801f00540068342800b00046058005002e000c006800f02ee12e2007c001000a000c00b800d105601844ac800f007207cc02882a3105e2ee44228a1700260a440234005800a005e1698000800b000c0028e7b068500160008003001e107c34780051852005c00c80451369006600086730cae287c5e1806d02f22f047398bbe802f302c00040058002003c20f801903e6005c00240198002003c20f8019002f0b1419880168033000400c868f17ce0b14322863f0d86) (q (ReplayFast.packedGroup 3 0x1f64019400780163614007832d1ac600243c680071aa2002c6c2800f065a358c004878d000e000441d8c71049d00266c2832d1ac608845a181e7001a00043ec808d000a18ec4ee811700120572007c05100020294001800f010633340058edb056200340018b5d0e9e045c4568c17072e1264025400f8016081c6388d84801701440018001037a000c01d800100e62e5c05287d90119002600f886d006a2194420864d064e2fb2003c045000221ec2dd88788003000c000804f000600ec01080130022003c11f4001801600040038101008600a400180090072000c02880228013002c000800300be001400480470c7e) (ReplayFast.packedGroup 2 0x42378064800300040018007190a004c5a18073000a0024103806b00290026003800300be02c2002c00700d20012003c0010006001c0108f0d00e600ec004800b18da31c412b80908017000c0038001004201cc01d800900620162004c00300a21ae2003c0070012000402880a48013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21771 : (runProg 6 (evenMask 217) (s21771,get4 s21771 0) p21771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  intro h20 h28 h52 h63 h64 h74 h76 h84 h90 h94 h104 h112 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s21771 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4592,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,Z6806,Z961,Z961⟩,(R u104 Z1862 104),(R u126 Z2809 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4935,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z6936 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2115 121),(R u62 Z3193 62)⟩,⟨⟨Z453,Z5606,Z453,Z453⟩,⟨(R u90 Z1433 90),Z7185,(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z2295,Z3530⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z6087,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u65 Z1701 65),Z7501,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u52 Z2576 52),Z3868⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4700,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z6840 u28 28),Z1023,Z1023⟩,(R u104 Z1951 104),Z2878⟩,⟨⟨(R u7 Z304 7),Z5019,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1229 u84 84),Z7019,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R Z2185 u74 74) u122 122),Z3328⟩,⟨⟨(R Z543 u76 76),Z5684,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 Z1504 62),Z7244,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u62 Z2368 62),Z3620⟩,⟨⟨(R u71 Z740 71),Z6728,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1752,(R Z7593 u28 28),Z1752,Z1752⟩,Z2655,Z4074⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,Z6878,Z1088,Z1088⟩,(R u7 Z1993 7),(R u121 Z2961 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z5284 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 Z1316 90),(R Z7064 u74 74),(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2233,Z3388⟩,⟨⟨Z605,Z5750,Z605,Z605⟩,⟨Z1600,Z7300,Z1600,Z1600⟩,(R u112 Z2428 112),Z3668⟩,⟨⟨(R u112 Z794 112),Z6750,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1789,(R Z7734 u28 28),Z1789,Z1789⟩,(R u52 Z2677 52),Z4340⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4849 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1129,Z6901,Z1129,Z1129⟩,(R u112 (R u104 Z2061 104) 112),(R u121 Z3060 121)⟩,⟨⟨(R u71 Z365 71),(R (R Z5507 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1375,(R Z7119 u74 74),Z1375,Z1375⟩,Z2258,Z3443⟩,⟨⟨Z647,(R (R Z5827 u63 63) u127 127),Z647,Z647⟩,⟨Z1650,Z7379,Z1650,Z1650⟩,(R u112 (R u104 Z2497 104) 112),Z3754⟩,⟨⟨(R u65 Z853 65),Z6772,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u52 Z1826 52),(R (R u117 Z2766 117) u125 125),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4618 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),Z6811,(R Z968 u84 84),(R Z968 u84 84)⟩,Z1893,(R u126 Z2816 126)⟩,⟨⟨Z268,Z4977,Z268,Z268⟩,⟨(R u71 Z1175 71),Z6950,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2123 121),(R u126 Z3207 126)⟩,⟨⟨Z493,(R (R Z5624 u63 63) u127 127),Z493,Z493⟩,⟨Z1469,(R Z7192 u28 28),Z1469,Z1469⟩,Z2334,Z3574⟩,⟨⟨(R u7 Z710 7),Z6497,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,Z7535,Z1723,Z1723⟩,(R (R Z2607 u116 116) u122 122),Z3877⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4707 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,Z6849,Z1051,Z1051⟩,Z1957,Z2913⟩,⟨⟨(R u7 Z315 7),(R (R Z5055 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1233 u84 84),(R Z7040 u74 74),(R Z1233 u84 84),(R Z1233 u84 84)⟩,Z2189,Z3352⟩,⟨⟨Z548,Z5696,Z548,Z548⟩,⟨(R u62 Z1516 62),(R Z7254 u28 28),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u126 Z2384 126),Z3637⟩,⟨⟨(R u71 Z748 71),(R Z6734 u74 74),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,Z7599,Z1757,Z1757⟩,Z2659,Z4110⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4828 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R Z6887 u74 74),Z1103,Z1103⟩,(R u104 (R u71 Z2007 71) 104),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z333 71),(R (R Z5312 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z7071 u74 74),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,Z2239,Z3415⟩,⟨⟨Z623,Z5774,Z623,Z623⟩,⟨(R Z1604 u127 127),(R Z7310 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u112 Z2434 112),Z3708⟩,⟨⟨(R u112 Z804 112),(R Z6754 u28 28),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1797,(R Z7753 u28 28),Z1797,Z1797⟩,(R u52 (R u20 Z2682 20) 52),(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4862 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),Z6913,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u104 Z2069 104),Z3104⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5520 u63 63) u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1384,(R (R Z7133 u28 28) u74 74),Z1384,Z1384⟩,(R Z2268 u48 48),Z3454⟩,⟨⟨Z652,Z5854,Z652,Z652⟩,⟨(R Z1656 u94 94),Z7414,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u112 Z2503 112),Z3822⟩,⟨⟨(R u20 Z877 20),Z6780,(R u20 Z877 20),(R u20 Z877 20)⟩,Z1833,(R (R u117 Z2771 117) u125 125),(R (R Z4510 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4648 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 (R u20 Z974 20) 52),Z6822,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,(R u117 Z1903 117),(R (R Z2851 u53 53) u63 63)⟩,⟨⟨Z290,Z4991,Z290,Z290⟩,⟨(R u20 Z1195 20),Z6967,(R u20 Z1195 20),(R u20 Z1195 20)⟩,Z2136,(R u126 Z3303 126)⟩,⟨⟨Z515,(R (R Z5651 u63 63) u127 127),Z515,Z515⟩,⟨Z1485,Z7202,Z1485,Z1485⟩,(R Z2344 u125 125),Z3596⟩,⟨⟨(R u7 Z719 7),Z6715,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,Z7572,Z1734,Z1734⟩,(R (R Z2612 u116 116) u122 122),Z3898⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4728 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),Z6856,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u104 Z1965 104),(R Z2926 u116 116)⟩,⟨⟨(R u71 Z320 71),Z5237,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z7044 u74 74),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2207,Z3372⟩,⟨⟨Z555,(R (R Z5701 u63 63) u127 127),Z555,Z555⟩,⟨Z1574,Z7265,Z1574,Z1574⟩,(R u126 Z2391 126),Z3645⟩,⟨⟨Z758,(R Z6739 u74 74),Z758,Z758⟩,⟨Z1761,Z7634,Z1761,Z1761⟩,(R Z2663 u116 116),Z4200⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4838 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1115,(R (R Z6891 u28 28) u74 74),Z1115,Z1115⟩,(R u71 Z2016 71),(R u57 Z3022 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z5453 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),(R Z7078 u74 74),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2244,Z3424⟩,⟨⟨Z631,Z5786,Z631,Z631⟩,⟨(R (R Z1628 u28 28) u64 64),Z7325,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u112 Z2486 112),Z3715⟩,⟨⟨(R u1 Z817 1),Z6758,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,Z7799,Z1814,Z1814⟩,(R u52 (R u20 Z2686 20) 52),(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨Z194,(R Z4874 u76 76),Z194,Z194⟩,⟨(R u7 Z1146 7),Z6921,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u112 (R u104 Z2074 104) 112),(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u1 Z392 1),(R (R Z5558 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,(R Z7145 u74 74),Z1389,Z1389⟩,(R u112 Z2273 112),Z3472⟩,⟨⟨Z663,(R (R Z5861 u63 63) u127 127),Z663,Z663⟩,⟨(R u1 Z1666 1),(R Z7446 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2541 121),Z3833⟩,⟨⟨(R u90 Z907 90),Z6785,(R u90 Z907 90),(R u90 Z907 90)⟩,Z1846,(R u62 Z2787 62),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4686,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z982 20),Z6830,(R u20 Z982 20),(R u20 Z982 20)⟩,Z1919,Z2858⟩,⟨⟨Z295,Z4997,Z295,Z295⟩,⟨Z1217,Z6983,Z1217,Z1217⟩,Z2160,Z3318⟩,⟨⟨Z535,Z5666,Z535,Z535⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7217 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u62 Z2356 62),Z3615⟩,⟨⟨(R u7 Z725 7),Z6720,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,(R Z7588 u28 28),Z1743,Z1743⟩,(R u52 Z2623 52),(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4746 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z6863,Z1076,Z1076⟩,Z1975,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z325 71),Z5266,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),(R Z7055 u74 74),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2223,Z3382⟩,⟨⟨Z564,Z5715,Z564,Z564⟩,⟨Z1584,Z7294,Z1584,Z1584⟩,(R Z2423 u48 48),Z3661⟩,⟨⟨(R Z781 u48 48),(R Z6744 u74 74),(R Z781 u48 48),(R Z781 u48 48)⟩,⟨Z1765,Z7705,Z1765,Z1765⟩,(R u52 (R u20 Z2670 20) 52),Z4316⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4844 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u94 94),(R Z6895 u74 74),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u71 Z2022 71),(R u121 Z3047 121)⟩,⟨⟨(R u71 Z361 71),Z5496,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,(R (R Z7097 u28 28) u74 74),Z1369,Z1369⟩,Z2251,Z3430⟩,⟨⟨Z638,(R (R Z5806 u63 63) u127 127),Z638,Z638⟩,⟨Z1638,(R Z7343 u28 28),Z1638,Z1638⟩,(R u112 Z2490 112),Z3729⟩,⟨⟨(R u65 Z845 65),Z6766,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1818,(R u117 Z2757 117),(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z6928,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2086 57),(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u65 Z428 65),(R (R Z5586 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,Z7173,Z1393,Z1393⟩,(R u112 Z2280 112),Z3517⟩,⟨⟨Z693,(R (R Z5868 u63 63) u127 127),Z693,Z693⟩,⟨(R u65 Z1694 65),Z7489,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2548 121),Z3860⟩,⟨⟨(R Z913 u84 84),Z6794,(R Z913 u84 84),(R Z913 u84 84)⟩,Z1853,(R u126 (R u117 Z2800 117) 126),Z4582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4602,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),Z6807,(R Z964 u84 84),(R Z964 u84 84)⟩,(R Z1868 u116 116),(R u126 Z2812 126)⟩,⟨⟨Z247,Z4954,Z247,Z247⟩,⟨(R u71 Z1171 71),Z6937,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2117 121),(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R Z461 u26 26),Z5608,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7188,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2310,Z3531⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z6127 u74 74),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u65 Z1703 65),Z7503,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2585,Z3873⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4702,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R Z6841 u28 28),Z1025,Z1025⟩,(R u104 Z1954 104),(R u52 Z2885 52)⟩,⟨⟨(R u7 Z305 7),(R (R Z5020 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1230 u84 84),(R Z7037 u74 74),(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R (R Z2186 u74 74) u122 122),Z3337⟩,⟨⟨(R Z544 u76 76),(R (R Z5686 u63 63) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u62 Z1509 62),(R Z7248 u28 28),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u126 (R u112 Z2377 112) 126),Z3632⟩,⟨⟨(R u71 Z742 71),(R Z6731 u74 74),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,(R Z7594 u28 28),Z1753,Z1753⟩,Z2656,Z4082⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1098,(R Z6884 u74 74),Z1098,Z1098⟩,(R u7 Z1995 7),(R u121 Z2962 121)⟩,⟨⟨(R u71 Z330 71),Z5301,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z7068 u74 74),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,Z2236,Z3390⟩,⟨⟨Z609,(R (R Z5752 u63 63) u127 127),Z609,Z609⟩,⟨(R Z1601 u127 127),Z7303,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u112 Z2429 112),Z3670⟩,⟨⟨Z798,Z6751,Z798,Z798⟩,⟨Z1790,(R Z7737 u28 28),Z1790,Z1790⟩,(R u52 Z2678 52),Z4348⟩⟩,⟨⟨⟨Z163,(R Z4853 u76 76),Z163,Z163⟩,⟨(R u7 Z1132 7),Z6904,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u104 Z2062 104),(R Z3069 u127 127)⟩,⟨⟨(R u71 Z366 71),(R (R Z5508 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1376,(R Z7121 u74 74),Z1376,Z1376⟩,Z2262,Z3445⟩,⟨⟨Z649,(R (R Z5831 u63 63) u127 127),Z649,Z649⟩,⟨Z1651,Z7398,Z1651,Z1651⟩,(R u112 (R u104 Z2498 104) 112),Z3756⟩,⟨⟨(R u65 Z854 65),Z6773,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1827,(R (R u117 Z2767 117) u125 125),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4619 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z969,Z6814,Z969,Z969⟩,(R Z1894 u53 53),(R u126 Z2818 126)⟩,⟨⟨Z269,(R (R Z4978 u63 63) u127 127),Z269,Z269⟩,⟨Z1177,Z6959,Z1177,Z1177⟩,(R u121 Z2125 121),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z499,(R (R Z5642 u63 63) u127 127),Z499,Z499⟩,⟨Z1470,Z7193,Z1470,Z1470⟩,Z2336,Z3575⟩,⟨⟨(R u7 Z713 7),(R Z6533 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,Z7567,Z1724,Z1724⟩,(R (R Z2608 u116 116) u122 122),Z3878⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4708 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1053 117),Z6850,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u104 Z1961 104),(R u104 Z2914 104)⟩,⟨⟨(R u7 Z317 7),(R (R Z5056 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1234 u84 84),(R Z7041 u74 74),(R Z1234 u84 84),(R Z1234 u84 84)⟩,Z2194,Z3353⟩,⟨⟨Z550,(R (R Z5697 u63 63) u127 127),Z550,Z550⟩,⟨(R u62 Z1520 62),Z7258,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u126 (R u112 Z2386 112) 126),Z3641⟩,⟨⟨(R u71 Z749 71),(R Z6735 u74 74),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,Z7601,Z1758,Z1758⟩,(R Z2660 u116 116),Z4112⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4829 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z6888 u74 74),Z1105,Z1105⟩,(R u104 (R u71 Z2010 71) 104),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z334,Z5431,Z334,Z334⟩,⟨Z1341,(R (R Z7072 u28 28) u74 74),Z1341,Z1341⟩,Z2240,Z3417⟩,⟨⟨Z625,Z5776,Z625,Z625⟩,⟨(R Z1605 u127 127),Z7320,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R Z2453 u127 127),Z3710⟩,⟨⟨(R Z805 u76 76),Z6755,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1799,Z7769,Z1799,Z1799⟩,(R u52 Z2683 52),(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4866 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),Z6918,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u112 (R u104 Z2070 104) 112),Z3107⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5529,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1385,(R (R Z7134 u28 28) u74 74),Z1385,Z1385⟩,(R u112 Z2269 112),Z3469⟩,⟨⟨Z653,Z5855,Z653,Z653⟩,⟨(R Z1658 u94 94),Z7416,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2507,Z3823⟩,⟨⟨(R u90 Z895 90),Z6782,(R u90 Z895 90),(R u90 Z895 90)⟩,(R u52 Z1834 52),Z2772,(R (R Z4512 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4676,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z976 20),Z6823,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u117 Z1905 117),(R u117 Z2852 117)⟩,⟨⟨Z292,Z4992,Z292,Z292⟩,⟨Z1197,Z6971,Z1197,Z1197⟩,Z2151,(R u126 (R u112 Z3304 112) 126)⟩,⟨⟨Z517,(R (R Z5652 u63 63) u127 127),Z517,Z517⟩,⟨Z1487,Z7206,Z1487,Z1487⟩,(R Z2345 u125 125),Z3611⟩,⟨⟨(R u7 Z720 7),Z6716,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1736,Z7575,Z1736,Z1736⟩,Z2613,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4730 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),Z6857,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u104 Z1966 104),(R u57 Z2938 57)⟩,⟨⟨(R u71 Z321 71),Z5245,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z7046 u74 74),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2212,Z3373⟩,⟨⟨Z557,Z5705,Z557,Z557⟩,⟨Z1580,Z7268,Z1580,Z1580⟩,(R u126 Z2393 126),Z3647⟩,⟨⟨Z770,(R Z6740 u74 74),Z770,Z770⟩,⟨Z1762,(R Z7688 u28 28),Z1762,Z1762⟩,(R Z2664 u116 116),Z4206⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4839 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,(R Z6892 u74 74),Z1118,Z1118⟩,(R u71 Z2018 71),(R u57 Z3033 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z5472 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1364 u28 28),(R Z7086 u74 74),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2245,Z3425⟩,⟨⟨Z632,(R (R Z5787 u63 63) u127 127),Z632,Z632⟩,⟨(R (R Z1629 u28 28) u64 64),Z7326,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u112 Z2487 112),Z3716⟩,⟨⟨(R u1 Z823 1),Z6760,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1815,Z7800,Z1815,Z1815⟩,(R u117 Z2746 117),(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4889 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z6922 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u112 (R u104 Z2076 104) 112),(R Z3120 u122 122)⟩,⟨⟨(R u1 Z398 1),(R (R Z5576 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,(R Z7148 u74 74),Z1390,Z1390⟩,(R u112 Z2274 112),Z3501⟩,⟨⟨Z675,(R (R Z5862 u63 63) u127 127),Z675,Z675⟩,⟨(R u1 Z1672 1),(R Z7449 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2542 121),Z3854⟩,⟨⟨(R u90 Z908 90),Z6786,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1848,(R u62 Z2789 62),Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4688,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 (R u20 Z983 20) 52),Z6832,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,Z1924,(R u117 Z2863 117)⟩,⟨⟨Z296,Z4999,Z296,Z296⟩,⟨Z1223,Z7005,Z1223,Z1223⟩,Z2164,Z3321⟩,⟨⟨Z538,Z5670,Z538,Z538⟩,⟨(R (R Z1497 u94 94) u125 125),Z7218,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u62 Z2358 62),Z3616⟩,⟨⟨(R u71 Z733 71),Z6724,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1744,(R Z7589 u28 28),Z1744,Z1744⟩,Z2632,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,Z6865,Z1077,Z1077⟩,Z1977,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z326 71),Z5274,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R Z7056 u74 74),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2224,Z3384⟩,⟨⟨(R Z569 u28 28),Z5723,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1585,Z7295,Z1585,Z1585⟩,(R (R Z2425 u48 48) u63 63),Z3663⟩,⟨⟨(R Z783 u48 48),(R Z6745 u74 74),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1773,Z7708,Z1773,Z1773⟩,(R u52 (R u20 Z2673 20) 52),Z4322⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4846 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),(R Z6897 u74 74),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u71 Z2023 71),(R u121 Z3048 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z5498 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1372,(R Z7098 u74 74),Z1372,Z1372⟩,Z2252,Z3437⟩,⟨⟨Z641,(R (R Z5810 u63 63) u127 127),Z641,Z641⟩,⟨Z1639,Z7366,Z1639,Z1639⟩,(R u112 (R u104 Z2491 104) 112),Z3750⟩,⟨⟨(R u65 Z847 65),Z6767,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1820,(R u117 Z2758 117),Z4473⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),Z6932,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2089 57),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u65 Z430 65),Z5588,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1421 90),Z7175,(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2282,Z3519⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z5872 u63 63) u127 127),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u65 Z1695 65),Z7490,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 (R u117 Z2550 117) 121),Z3861⟩,⟨⟨(R u20 Z926 20),Z6795,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u104 Z1855 104),(R u126 (R u117 Z2803 117) 126),(R (R Z4586 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4610,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z966 u84 84),(R Z6808 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,Z1871,(R u126 Z2813 126)⟩,⟨⟨Z261,(R (R Z4965 u63 63) u127 127),Z261,Z261⟩,⟨(R u71 Z1172 71),Z6939,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2119 121),(R u126 Z3201 126)⟩,⟨⟨Z462,Z5614,Z462,Z462⟩,⟨Z1447,Z7189,Z1447,Z1447⟩,Z2323,Z3534⟩,⟨⟨Z705,Z6245,Z705,Z705⟩,⟨Z1706,Z7513,Z1706,Z1706⟩,Z2596,Z3874⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4704,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R Z6844 u28 28),Z1044,Z1044⟩,Z1955,(R u104 Z2907 104)⟩,⟨⟨(R u7 Z306 7),(R (R Z5028 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1231 u84 84),(R Z7038 u74 74),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R (R Z2187 u74 74) u122 122),Z3341⟩,⟨⟨Z545,Z5693,Z545,Z545⟩,⟨(R u62 Z1510 62),(R Z7250 u28 28),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u126 Z2380 126),Z3633⟩,⟨⟨(R u71 Z745 71),(R Z6732 u74 74),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1754,(R Z7596 u28 28),Z1754,Z1754⟩,Z2657,Z4086⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1100,(R Z6885 u74 74),Z1100,Z1100⟩,(R u7 Z1996 7),(R u121 Z2963 121)⟩,⟨⟨(R u71 Z331 71),Z5310,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z7069 u74 74),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,Z2237,Z3412⟩,⟨⟨Z620,Z5759,Z620,Z620⟩,⟨(R Z1602 u127 127),Z7308,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u112 Z2431 112),Z3677⟩,⟨⟨(R u112 Z799 112),Z6752,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1791,(R Z7744 u28 28),Z1791,Z1791⟩,(R u52 (R u20 Z2679 20) 52),Z4360⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4858 u63 63) u76 76) u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),Z6905,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u112 (R u104 Z2064 104) 112),Z3071⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5509,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1377,(R Z7124 u74 74),Z1377,Z1377⟩,(R Z2264 u48 48),Z3446⟩,⟨⟨Z650,(R (R Z5836 u63 63) u127 127),Z650,Z650⟩,⟨(R Z1654 u94 94),Z7412,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u112 Z2499 112),Z3763⟩,⟨⟨(R u65 Z856 65),Z6776,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u52 Z1828 52),(R (R u117 Z2769 117) u125 125),Z4502⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4620 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z971 20),Z6818,(R u20 Z971 20),(R u20 Z971 20)⟩,(R Z1897 u53 53),Z2825⟩,⟨⟨Z287,Z4989,Z287,Z287⟩,⟨Z1182,Z6960,Z1182,Z1182⟩,(R u121 Z2126 121),(R u126 Z3301 126)⟩,⟨⟨Z503,(R (R Z5646 u63 63) u127 127),Z503,Z503⟩,⟨Z1472,Z7194,Z1472,Z1472⟩,Z2339,Z3589⟩,⟨⟨(R u7 Z714 7),(R Z6713 u74 74),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R Z7568 u28 28),Z1726,Z1726⟩,(R (R Z2610 u116 116) u122 122),Z3879⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),Z6852,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u104 Z1962 104),(R u104 Z2920 104)⟩,⟨⟨(R u71 Z318 71),(R (R Z5221 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R Z7042 u74 74),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2196,Z3355⟩,⟨⟨Z551,Z5699,Z551,Z551⟩,⟨Z1553,Z7261,Z1553,Z1553⟩,(R u126 (R u112 Z2388 112) 126),Z3642⟩,⟨⟨(R u71 Z751 71),(R Z6737 u74 74),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1759,Z7602,Z1759,Z1759⟩,(R Z2661 u116 116),Z4114⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4835 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z6889 u74 74),Z1108,Z1108⟩,(R u104 (R u71 Z2012 71) 104),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z335 7),Z5440,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R Z7073 u74 74),Z1358,Z1358⟩,Z2241,Z3420⟩,⟨⟨Z628,Z5777,Z628,Z628⟩,⟨Z1606,(R Z7322 u28 28),Z1606,Z1606⟩,(R u112 (R u104 Z2482 104) 112),Z3712⟩,⟨⟨Z811,Z6756,Z811,Z811⟩,⟨Z1805,Z7772,Z1805,Z1805⟩,(R u52 (R u20 Z2684 20) 52),Z4392⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4867 u63 63) u76 76) u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z6919,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u112 (R u104 Z2071 104) 112),Z3116⟩,⟨⟨Z387,(R (R Z5531 u63 63) u127 127),Z387,Z387⟩,⟨Z1387,(R Z7137 u74 74),Z1387,Z1387⟩,Z2270,Z3470⟩,⟨⟨Z654,(R (R Z5856 u63 63) u127 127),Z654,Z654⟩,⟨Z1659,Z7435,Z1659,Z1659⟩,(R u121 Z2535 121),Z3824⟩,⟨⟨Z897,(R Z6783 u28 28),Z897,Z897⟩,(R u52 Z1838 52),(R u62 Z2783 62),Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4682,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 (R u20 Z977 20) 52),Z6826,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,(R u117 Z1911 117),(R u117 Z2854 117)⟩,⟨⟨Z293,Z4993,Z293,Z293⟩,⟨(R u20 Z1200 20),Z6973,(R u20 Z1200 20),(R u20 Z1200 20)⟩,Z2157,(R u126 Z3305 126)⟩,⟨⟨Z518,Z5653,Z518,Z518⟩,⟨Z1490,Z7215,Z1490,Z1490⟩,(R Z2346 u125 125),Z3613⟩,⟨⟨(R u7 Z722 7),Z6718,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1740,(R Z7578 u28 28),Z1740,Z1740⟩,(R u52 Z2619 52),(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4732 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1067 117),Z6859,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z1968,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z5246 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z7049 u74 74),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2217,Z3375⟩,⟨⟨Z559,(R (R Z5706 u63 63) u127 127),Z559,Z559⟩,⟨Z1581,Z7275,Z1581,Z1581⟩,(R u126 Z2394 126),Z3649⟩,⟨⟨Z779,(R Z6741 u74 74),Z779,Z779⟩,⟨Z1763,(R Z7690 u28 28),Z1763,Z1763⟩,(R u52 Z2667 52),Z4246⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4840 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R Z6893 u74 74),Z1121,Z1121⟩,(R u71 Z2019 71),(R u57 Z3034 57)⟩,⟨⟨(R u7 Z340 7),(R (R Z5480 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1365 u28 28),(R Z7095 u74 74),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2246,Z3427⟩,⟨⟨Z635,(R (R Z5788 u63 63) u127 127),Z635,Z635⟩,⟨(R (R Z1632 u28 28) u64 64),Z7329,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u112 (R u104 Z2488 104) 112),Z3725⟩,⟨⟨(R u65 Z840 65),Z6761,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1816,(R u117 Z2748 117),Z4434⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4891 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z6923,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u104 Z2079 104),(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u65 Z424 65),(R (R Z5580 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R Z7154 u74 74),Z1391,Z1391⟩,Z2276,Z3503⟩,⟨⟨Z680,Z5866,Z680,Z680⟩,⟨(R u65 Z1689 65),Z7453,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 (R u117 Z2544 117) 121),Z3858⟩,⟨⟨Z909,Z6789,Z909,Z909⟩,(R u104 Z1849 104),(R u62 Z2790 62),Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4692 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 (R u20 Z986 20) 52),Z6835,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,Z1931,(R u117 Z2864 117)⟩,⟨⟨Z297,(R (R Z5001 u63 63) u127 127),Z297,Z297⟩,⟨Z1224,Z7009,Z1224,Z1224⟩,Z2173,Z3323⟩,⟨⟨(R Z540 u76 76),(R (R Z5671 u63 63) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7220,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u62 Z2365 62),Z3617⟩,⟨⟨(R u71 Z736 71),Z6725,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,(R Z7590 u28 28),Z1746,Z1746⟩,Z2651,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4771 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,Z6866,Z1079,Z1079⟩,(R u7 Z1990 7),(R u121 Z2956 121)⟩,⟨⟨(R u71 Z327 71),(R (R Z5276 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),(R (R Z7058 u28 28) u74 74),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2226,Z3385⟩,⟨⟨(R Z570 u28 28),Z5729,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1590,(R Z7297 u28 28),Z1590,Z1590⟩,(R (R Z2426 u48 48) u63 63),Z3665⟩,⟨⟨(R Z784 u48 48),Z6748,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1787,Z7714,Z1787,Z1787⟩,(R u52 (R u20 Z2675 20) 52),Z4328⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4847 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u94 94),(R Z6898 u74 74),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u104 Z2057 104),(R u121 Z3058 121)⟩,⟨⟨(R u71 Z363 71),Z5500,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,(R Z7103 u74 74),Z1373,Z1373⟩,Z2256,Z3439⟩,⟨⟨Z644,(R (R Z5815 u63 63) u127 127),Z644,Z644⟩,⟨Z1640,Z7367,Z1640,Z1640⟩,(R u112 Z2493 112),Z3752⟩,⟨⟨(R u65 Z849 65),Z6768,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u52 Z1821 52),(R u117 Z2761 117),Z4478⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),Z6933,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 Z2091 57),(R u62 Z3181 62)⟩,⟨⟨(R u65 Z431 65),Z5589,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1424 90),(R Z7178 u28 28),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u112 Z2285 112),Z3521⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z6059,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u65 Z1698 65),(R Z7491 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 (R u117 Z2551 117) 121),Z3863⟩,⟨⟨Z943,(R Z6796 u28 28),Z943,Z943⟩,(R u104 Z1857 104),(R u126 (R u117 Z2806 117) 126),(R (R Z4588 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4614,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),Z6809,(R Z967 u84 84),(R Z967 u84 84)⟩,Z1873,(R u126 Z2815 126)⟩,⟨⟨Z267,Z4967,Z267,Z267⟩,⟨(R u71 Z1174 71),Z6942,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2121 121),(R u126 Z3202 126)⟩,⟨⟨(R Z464 u26 26),(R (R Z5616 u63 63) u127 127),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1461,Z7191,Z1461,Z1461⟩,Z2330,Z3572⟩,⟨⟨(R u7 Z707 7),Z6359,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z7522 u28 28),Z1712,Z1712⟩,Z2605,Z3875⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4706 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1046 u53 53),Z6848,(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z1956,(R u104 Z2912 104)⟩,⟨⟨(R u7 Z312 7),(R (R Z5046 u63 63) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1232,(R Z7039 u74 74),Z1232,Z1232⟩,(R (R Z2188 u74 74) u122 122),Z3351⟩,⟨⟨Z547,Z5695,Z547,Z547⟩,⟨(R u62 Z1515 62),(R Z7253 u28 28),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u126 Z2382 126),Z3635⟩,⟨⟨(R u71 Z746 71),(R Z6733 u74 74),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z7598,Z1756,Z1756⟩,Z2658,Z4100⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4826 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,(R Z6886 u74 74),Z1102,Z1102⟩,(R u7 Z1997 7),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z332 71),(R (R Z5311 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z7070 u74 74),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,Z2238,Z3413⟩,⟨⟨Z621,(R (R Z5760 u63 63) u127 127),Z621,Z621⟩,⟨(R Z1603 u127 127),Z7309,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u112 Z2432 112),Z3707⟩,⟨⟨(R u112 Z800 112),Z6753,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1794,(R Z7750 u28 28),Z1794,Z1794⟩,(R u52 (R u20 Z2681 20) 52),Z4362⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4859 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1137 7),Z6910,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u112 (R u104 Z2067 104) 112),(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z368 71),Z5519,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1378,(R (R Z7128 u28 28) u74 74),Z1378,Z1378⟩,Z2266,Z3447⟩,⟨⟨Z651,(R (R Z5837 u63 63) u127 127),Z651,Z651⟩,⟨(R Z1655 u94 94),(R Z7413 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u112 (R u104 Z2500 104) 112),Z3783⟩,⟨⟨Z864,Z6779,Z864,Z864⟩,(R u52 Z1832 52),(R (R u117 Z2770 117) u125 125),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4628,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z973 20),Z6820,(R u20 Z973 20),(R u20 Z973 20)⟩,(R u117 Z1900 117),(R Z2848 u53 53)⟩,⟨⟨Z289,(R (R Z4990 u63 63) u127 127),Z289,Z289⟩,⟨(R u20 Z1193 20),(R Z6961 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u121 Z2128 121),(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨Z514,Z5650,Z514,Z514⟩,⟨Z1484,Z7198,Z1484,Z1484⟩,(R Z2342 u125 125),Z3591⟩,⟨⟨(R u7 Z716 7),Z6714,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,Z7569,Z1729,Z1729⟩,(R Z2611 u122 122),Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),Z6853,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u104 Z1963 104),(R u104 Z2924 104)⟩,⟨⟨(R u71 Z319 71),(R (R Z5234 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z7043 u28 28) u74 74),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2198,Z3359⟩,⟨⟨Z553,Z5700,Z553,Z553⟩,⟨Z1554,Z7262,Z1554,Z1554⟩,(R u126 (R u112 Z2390 112) 126),Z3644⟩,⟨⟨Z754,(R (R Z6738 u28 28) u74 74),Z754,Z754⟩,⟨Z1760,Z7614,Z1760,Z1760⟩,(R Z2662 u116 116),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R Z6890 u74 74),Z1114,Z1114⟩,(R u104 (R u71 Z2013 71) 104),(R u57 Z3021 57)⟩,⟨⟨(R u7 Z336 7),Z5451,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1362 u28 28),(R Z7074 u74 74),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2242,Z3422⟩,⟨⟨Z629,(R (R Z5782 u63 63) u127 127),Z629,Z629⟩,⟨Z1614,Z7323,Z1614,Z1614⟩,(R u112 (R u104 Z2485 104) 112),Z3713⟩,⟨⟨(R u1 Z814 1),Z6757,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,Z7778,Z1813,Z1813⟩,(R u52 (R u20 Z2685 20) 52),Z4412⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4873 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),Z6920,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u112 (R u104 Z2073 104) 112),(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u1 Z389 1),(R (R Z5550 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,(R Z7141 u74 74),Z1388,Z1388⟩,Z2271,Z3471⟩,⟨⟨Z657,Z5860,Z657,Z657⟩,⟨(R u1 Z1663 1),(R Z7444 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 (R u117 Z2538 117) 121),Z3830⟩,⟨⟨(R u90 Z899 90),Z6784,(R u90 Z899 90),(R u90 Z899 90)⟩,(R u104 Z1845 104),(R u62 Z2786 62),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z6829 u28 28),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,(R u117 Z1914 117),(R u117 Z2855 117)⟩,⟨⟨Z294,Z4996,Z294,Z294⟩,⟨Z1212,Z6974,Z1212,Z1212⟩,Z2159,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨Z519,(R (R Z5662 u63 63) u127 127),Z519,Z519⟩,⟨(R (R Z1495 u94 94) u125 125),Z7216,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u62 Z2354 62),Z3614⟩,⟨⟨(R u7 Z723 7),Z6719,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,Z7579,Z1741,Z1741⟩,(R u52 Z2620 52),(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4739 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,Z6860,Z1070,Z1070⟩,Z1969,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z324 71),(R (R Z5257 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1274 121),(R Z7054 u74 74),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2220,Z3376⟩,⟨⟨Z561,(R (R Z5707 u63 63) u127 127),Z561,Z561⟩,⟨Z1582,Z7293,Z1582,Z1582⟩,Z2401,Z3651⟩,⟨⟨(R Z780 u48 48),(R Z6742 u74 74),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1764,Z7701,Z1764,Z1764⟩,(R u52 Z2669 52),(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4843 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1123 u94 94),(R Z6894 u74 74),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u71 Z2021 71),(R u121 Z3046 121)⟩,⟨⟨(R u7 Z342 7),Z5494,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1366 u28 28),(R Z7096 u74 74),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2250,Z3428⟩,⟨⟨Z637,Z5793,Z637,Z637⟩,⟨Z1637,Z7332,Z1637,Z1637⟩,(R u112 (R u104 Z2489 104) 112),Z3727⟩,⟨⟨(R u65 Z843 65),Z6764,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1817,(R u117 Z2755 117),Z4440⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4895 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z6925,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2083,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u65 Z427 65),(R (R Z5585 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,(R Z7155 u74 74),Z1392,Z1392⟩,(R u112 Z2279 112),Z3505⟩,⟨⟨Z687,(R (R Z5867 u63 63) u127 127),Z687,Z687⟩,⟨(R u65 Z1692 65),Z7457,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2547 121),Z3859⟩,⟨⟨(R u90 Z910 90),Z6793,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u104 Z1851 104),(R u62 Z2792 62),Z4578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4698,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z6839 u28 28),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,(R Z1950 u40 40),(R Z2876 u127 127)⟩,⟨⟨Z298,Z5012,Z298,Z298⟩,⟨Z1228,Z7018,Z1228,Z1228⟩,(R Z2183 u122 122),Z3326⟩,⟨⟨(R Z541 u76 76),(R (R Z5679 u63 63) u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1499 u125 125),Z7223,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u62 Z2367 62),Z3619⟩,⟨⟨(R u71 Z739 71),Z6727,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1750,(R Z7591 u28 28),Z1750,Z1750⟩,Z2652,(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4781 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,Z6871,Z1082,Z1082⟩,(R u7 Z1992 7),(R u121 Z2957 121)⟩,⟨⟨(R u71 Z328 71),Z5282,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),(R Z7059 u74 74),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2230,Z3386⟩,⟨⟨Z599,Z5741,Z599,Z599⟩,⟨Z1591,Z7298,Z1591,Z1591⟩,(R Z2427 u63 63),Z3666⟩,⟨⟨(R u112 Z788 112),Z6749,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1788,(R Z7733 u28 28),Z1788,Z1788⟩,(R u52 (R u20 Z2676 20) 52),Z4334⟩⟩,⟨⟨⟨Z141,(R (R (R Z4848 u63 63) u76 76) u127 127),Z141,Z141⟩,⟨(R Z1128 u94 94),(R Z6900 u74 74),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u112 (R u104 Z2058 104) 112),(R u121 Z3059 121)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5502 u63 63) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1374,(R Z7107 u74 74),Z1374,Z1374⟩,Z2257,Z3441⟩,⟨⟨Z646,(R (R Z5816 u63 63) u127 127),Z646,Z646⟩,⟨Z1649,Z7370,Z1649,Z1649⟩,(R u112 (R u104 Z2495 104) 112),Z3753⟩,⟨⟨(R u65 Z851 65),Z6770,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1822,(R u117 Z2764 117),Z4484⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4925,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z6934,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2112 121),(R u62 Z3183 62)⟩,⟨⟨(R Z436 u74 74),(R (R Z5597 u63 63) u127 127),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1427,Z7179,Z1427,Z1427⟩,(R Z2292 u76 76),Z3524⟩,⟨⟨(R Z702 u94 94),Z6071,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1700 65),Z7492,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2560,Z3866⟩,⟨⟨Z958,Z6797,Z958,Z958⟩,Z1859,(R u126 (R u117 Z2807 117) 126),Z4590⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21771 ok21771)
