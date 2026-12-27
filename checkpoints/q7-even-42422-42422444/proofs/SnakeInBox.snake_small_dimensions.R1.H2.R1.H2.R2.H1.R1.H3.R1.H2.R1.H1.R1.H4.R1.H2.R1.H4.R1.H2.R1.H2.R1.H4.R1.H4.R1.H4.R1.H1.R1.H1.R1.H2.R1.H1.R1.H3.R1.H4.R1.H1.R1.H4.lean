import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s33953 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195211) (lf 1044943977549987910) (lf 90117)) (node (lf 10625612834976808796176) (lf 6862963500321660567580) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 8412724203990356328502) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 8191120055436793167880) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1400971) (lf 3416479) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 8855464061865049227292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285601153092) (lf 112163071557696) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 131957436235950) (lf 882806691430170636) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14161240211) (lf 837769595577647158) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 14227767336) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061571270) (lf 8412679184486756958292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315055288) (lf 882806692101259286) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 32437539397651) (lf 1117009264881107028) (lf 32437539397651) (lf 32437539397651)) (node (lf 104466155389082) (lf 7896161321232462676012) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101321375) (lf 9150666050922397696102) (lf 15101321375) (lf 15101321375)) (node (lf 3195163) (lf 8191327234213792120864) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (node (lf 12953329809) (lf 8264961085922410414108) (lf 12953329809) (lf 12953329809)) (node (lf 15369609413) (lf 7822284280641524072506) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642281) (lf 5534689831825006821388) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7527046286980976582794) (lf 954848892238331932) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11068532859376786292748) (lf 1035922479140667432) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449731143) (lf 8412724209487914467392) (lf 7449731143) (lf 7449731143)) (node (lf 16175177961) (lf 828750302298767380) (lf 16175177961) (lf 16175177961))) (node (node (lf 14295408773) (lf 12214255627) (lf 14295408773) (lf 14295408773)) (node (lf 12282388627) (lf 1117018059967332392) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930391) (lf 9150621005030519259220) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249018097) (lf 7969885235038023893014) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143888236565) (lf 1117015862219309152) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893935505438) (lf 9150593961442522431532) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101272225) (lf 101166210785318) (lf 15101272225) (lf 15101272225)) (node (lf 3326247) (lf 999900283486847014) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 1876131) (lf 864776897476165660) (lf 1876131) (lf 1876131)) (node (lf 15503909063) (lf 8265096210403906191418) (lf 15503909063) (lf 15503909063)) (node (lf 61030076604459) (lf 6272568601973985820684) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433735) (lf 102263909990440) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 864793387331960872) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 136352327729216) (lf 14295916739) (lf 14295916739)) (node (lf 111830139851395718072385586) (lf 7010456384819777716246) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429708439) (lf 12483387450) (lf 14429708439) (lf 14429708439)) (node (lf 105015642841255) (lf 8412535047308448284716) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967005339) (lf 8855473100950141190230) (lf 14967005339) (lf 14967005339)) (node (lf 3514795) (lf 828753601236353050) (lf 3514795) (lf 3514795))) (node (node (lf 121506572230797) (lf 1117019160754192486) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 7527109351664846848054) (lf 1581121) (lf 1581121)) (node (lf 59930162520133) (lf 6493920521460625080328) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244337) (lf 1044936280029069354) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 1035927981061849222) (lf 8855392004271011168284) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1908953) (lf 123157785346106) (lf 1908953) (lf 1908953)) (node (lf 16175177933) (lf 8560009903114404757516) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879587985) (lf 1105960) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 12885426216) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573217428) (lf 123158993305676) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986667575) (lf 8560036930209727168534) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942549) (lf 1080976070084001868) (lf 14563942549) (lf 14563942549)) (node (lf 136902151184567) (lf 8265006130714777223212) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810645) (lf 1117015860944126048) (lf 1810645) (lf 1810645)) (node (lf 3244303) (lf 6494001599448057430048) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 16644137080) (lf 6375596059) (lf 6375596059)) (node (lf 869299194036617376) (lf 8486421108292781178934) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 108203214782563847118798886) (lf 8191047997842755108872) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440961) (lf 8781541988576371720240) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 1044953873154637912) (lf 155659)) (node (lf 10625756967207516209168) (lf 7895981168451274506268) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 55531042086981) (lf 123157516910646) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266164902) (lf 891813890416492552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217707533) (lf 3539325) (lf 42334217707533) (lf 42334217707533)) (node (lf 6862972516324592599178) (lf 1080949679992946716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832738507) (lf 8486457142587358347328) (lf 14832738507) (lf 14832738507)) (node (lf 1974385) (lf 7969849200743446724620) (lf 1974385) (lf 1974385))) (node (node (lf 10182981046450943836164) (lf 954863185889493046) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1080969475564880044) (lf 1080981565829988392) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9076798002144061472918) (lf 8412724220483030745172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007675) (lf 1044936278686892054) (lf 1007675) (lf 1007675))) (node (node (lf 10404224882845061103626) (lf 14228217940) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4094124061) (lf 8855392013067104190508) (lf 4094124061) (lf 4094124061)) (node (lf 53332690018337) (lf 16107044970) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391773) (lf 7010528451209908797478) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 7822257242551085383708) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 8486367067296275890234) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835916005) (lf 6272559594774731063308) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647185) (lf 1035913685262712860) (lf 647185) (lf 647185)) (node (lf 11879686315) (lf 11543085096) (lf 11879686315) (lf 11879686315)) (node (lf 1679505) (lf 123158187999296) (lf 1679505) (lf 1679505)) (node (lf 16175145137) (lf 6494001592850987663380) (lf 16175145137) (lf 16175145137))) (node (node (lf 14295474325) (lf 954865384912748602) (lf 14295474325) (lf 14295474325)) (node (lf 1515669) (lf 1117019159478976552) (lf 1515669) (lf 1515669)) (node (lf 16711885015) (lf 14227947604) (lf 16711885015) (lf 16711885015)) (node (lf 17248952513) (lf 8191327228716233981974) (lf 17248952513) (lf 17248952513))) (node (node (lf 18143888187405) (lf 1035953267949748324) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405487) (lf 9150611975841031946284) (lf 106115691405487) (lf 106115691405487)) (node (lf 6913040483) (lf 101166881923120) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 7453340380972290916390) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1155205) (lf 3441003) (lf 1155205) (lf 1155205)) (node (lf 1876101) (lf 7822338307344378200092) (lf 1876101) (lf 1876101)) (node (lf 14564253893) (lf 9150539925943575281722) (lf 14564253893) (lf 14564253893)) (node (lf 1941613) (lf 7305586270103599759372) (lf 1941613) (lf 1941613))) (node (node (lf 1140957193) (lf 116557561364520) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 102261695397928) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 8855392030659290234956) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 6272613643467817746454) (lf 1859795) (lf 1859795))) (node (node (lf 10805764245) (lf 1080969471201902603) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322647) (lf 7527109346167288709164) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060556353690) (lf 14362165334) (lf 122060556353690) (lf 122060556353690)) (node (lf 3211529) (lf 7453232287984164061210) (lf 3211529) (lf 3211529))) (node (node (lf 720662262378037388) (lf 131950724382826) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1441187619047702560) (lf 8855274924974350483510) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 13134604257418382426180) (lf 5682272789415183171592) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3408183) (lf 8781695107665167712298) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740061023700435124228) (lf 3252619) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727649128487) (lf 8412679153700431380508) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 125356808634426) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 7010510422517748121612) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 837764098019508268) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 1026932871938015272) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 9150611993433217990732) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 7305676347593705472022) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458889) (lf 13690830859) (lf 12416458889) (lf 12416458889)) (node (lf 2039993) (lf 8855301941074556616748) (lf 2039993) (lf 2039993)) (node (lf 15101305037) (lf 1035953265735155812) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 8560036935707285307424) (lf 3178773) (lf 3178773))) (node (node (lf 10805829787) (lf 864776894657396764) (lf 10805829787) (lf 10805829787)) (node (lf 1153027619828400288) (lf 8265096208204882935862) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 131407277777095) (lf 7969714090555602108424) (lf 131407277777095) (lf 131407277777095)) (node (lf 3547567) (lf 882809992917844030) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 1071984267011932264) (lf 548883)) (node (lf 12953329823) (lf 774704904928591900) (lf 12953329823) (lf 12953329823)) (node (lf 11953940565911115702276) (lf 125356540198966) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 66527500755045) (lf 1044936277747367944) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 85764591550475) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837765199679471754) (lf 819749693805658152) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13758931085) (lf 116561118134336) (lf 13758931085) (lf 13758931085)) (node (lf 1657386792662171696) (lf 7010438369321756573716) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1220755) (lf 1026920779927552054) (lf 1220755) (lf 1220755)) (node (lf 1080969475564863632) (lf 1035951066443415592) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526963769431) (lf 9150593983432754987092) (lf 66526963769431) (lf 66526963769431)) (node (lf 893021) (lf 7969849206241004863510) (lf 893021) (lf 893021))) (node (node (lf 102814874558611) (lf 1080981567373705302) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 963864885371519020) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348640) (lf 666609718516678668) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211553) (lf 828759099599880230) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 1466531) (lf 9150422815860589019164) (lf 1466531) (lf 1466531)) (node (lf 56630687883331) (lf 105565599039546) (lf 56630687883331) (lf 56630687883331)) (node (lf 16712016103) (lf 7231790286609372577804) (lf 16712016103) (lf 16712016103))) (node (node (lf 81605370723245044590002182) (lf 1116978478823964700) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739125901) (lf 963870381587218472) (lf 130303739125901) (lf 130303739125901)) (node (lf 1843345) (lf 125357211287616) (lf 1843345) (lf 1843345)) (node (lf 1007735) (lf 8560036929110215540756) (lf 1007735) (lf 1007735))) (node (node (lf 10256777031044682629126) (lf 1026922978950807610) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512784544503578662) (lf 1117024657037197352) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885013) (lf 8412724221582542372950) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 8781695096670051434518) (lf 3187075) (lf 3187075))) (node (node (lf 33537050976269) (lf 1117018061242564708) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015911309487) (lf 126455380754476) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504023779) (lf 5460866824533992112136) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 8560262118987189125158) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1613957) (lf 3244399) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 918820093004709916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630345) (lf 963872581952913466) (lf 1630345) (lf 1630345)) (node (lf 7315742765) (lf 6272586616372495335436) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473609) (lf 125351036780555) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 954868679756480552) (lf 7449600047) (lf 7449600047)) (node (lf 51133264076869) (lf 8412679180088710447180) (lf 51133264076869) (lf 51133264076869)) (node (lf 991349) (lf 7231844335302459260950) (lf 991349) (lf 991349))) (node (node (lf 10805764233) (lf 12885426187) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651925142) (lf 8486340038001930223660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 1026943867457142880) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 828755800259641370) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489035404) (lf 1138794) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115691389089) (lf 7896071254737473241142) (lf 106115691389089) (lf 106115691389089)) (node (lf 15638241477) (lf 7010438362724686807048) (lf 15638241477) (lf 15638241477)) (node (lf 3391803) (lf 909828291610361904) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1187977) (lf 3449251) (lf 1187977) (lf 1187977)) (node (lf 1333122667527872550) (lf 117658213859356) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 12175328513094792527882) (lf 131953878499386) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856929871) (lf 6494019602851450667020) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10134659219) (lf 94565113888779) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 13690830888) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 9150621000632472748108) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164312) (lf 7010555464011580047382) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 828750302433935496) (lf 1008922874092453972) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 94905178124558541550665770) (lf 7896125292435443646508) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832738461) (lf 1080989262411546724) (lf 14832738461) (lf 14832738461)) (node (lf 3326229) (lf 8560081971703559094304) (lf 3326229) (lf 3326229))) (node (node (lf 10671579287) (lf 1008892084880736284) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 8855392018564662329398) (lf 5033746499) (lf 5033746499)) (node (lf 128108608413863) (lf 828753600028393480) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342661) (lf 999903583229689918) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 8191327250706466537534) (lf 1138821)) (node (lf 15100813469) (lf 6863008536317934354460) (lf 15100813469) (lf 15100813469)) (node (lf 117111747289283) (lf 12214681654) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500754985) (lf 7969849198544423469064) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112711552966797) (lf 837755301926486044) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926672416811) (lf 954857684640038952) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302214727) (lf 963875880487796800) (lf 5302214727) (lf 5302214727)) (node (lf 132507192074417) (lf 6272586620770541846548) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295408787) (lf 1080963975456096310) (lf 14295408787) (lf 14295408787)) (node (lf 1466531) (lf 15033172008) (lf 1466531) (lf 1466531)) (node (lf 1549304248956297302) (lf 9150611997831264501844) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2105581) (lf 7305793441184017317910) (lf 2105581) (lf 2105581))) (node (node (lf 12550660251) (lf 14362435670) (lf 12550660251) (lf 12550660251)) (node (lf 35738356211743) (lf 8412724198492798189612) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025179297) (lf 792710508485935116) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211559) (lf 882806693175001126) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3506533) (lf 4630585349) (lf 4630585349)) (node (lf 15235080355) (lf 7896071240443822080028) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504854511622) (lf 8486421110491804434490) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16712081641) (lf 8191020978444014092300) (lf 16712081641) (lf 16712081641))) (node (node (lf 1433745) (lf 94567060045864) (lf 1433745) (lf 1433745)) (node (lf 15906218125) (lf 100062672109608) (lf 15906218125) (lf 15906218125)) (node (lf 1728595) (lf 1080969471202246720) (lf 1728595) (lf 1728595)) (node (lf 1007715) (lf 855785094202769428) (lf 1007715) (lf 1007715))) (node (node (lf 10671546515) (lf 1080966174479351866) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091751) (lf 7084369473998944649260) (lf 105015777091751) (lf 105015777091751)) (node (lf 2040025) (lf 123159664394326) (lf 2040025) (lf 2040025)) (node (lf 3318163) (lf 7305631313796454940698) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736230924) (lf 15301959780) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 864796144299327646) (lf 9150666019036560490540) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15504007331) (lf 7453115184498247565320) (lf 15504007331) (lf 15504007331)) (node (lf 3457325) (lf 855785095679164458) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3342703) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 8265096193911231774748) (lf 127005875298467) (lf 127005875298467)) (node (lf 1908933) (lf 8412724206189379584058) (lf 1908933) (lf 1908933)) (node (lf 7315693645) (lf 7305604284502109274124) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 9329000488) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 1035933474257109032) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726246480931749908) (lf 8412724216084984234060) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147495) (lf 8560009908611962896406) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563860617) (lf 1035940073541779532) (lf 14563860617) (lf 14563860617)) (node (lf 12953526455) (lf 102266124582956) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 8855473106447699329120) (lf 6241820749) (lf 6241820749)) (node (lf 3260685) (lf 1044936278955327514) (lf 3260685) (lf 3260685))) (node (node (lf 4228128799) (lf 16107266160) (lf 4228128799) (lf 4228128799)) (node (lf 106115288670369) (lf 7822338321638029361206) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616135) (lf 8191029983444245594120) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309887) (lf 1071957878195994672) (lf 3309887) (lf 3309887)))) (node (node (node (lf 352267) (lf 3187075) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 8855446047466539712540) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 8486421113790339317824) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143666798638) (lf 8560054939110678544396) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10403111059) (lf 1116987274916986924) (lf 10403111059) (lf 10403111059)) (node (lf 91882494582086001678942224) (lf 1035944469373550632) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976631447) (lf 13691076684) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303956300009) (lf 8191147084731138834454) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 972878685320429704) (lf 116555346771979) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015911276699) (lf 918828889097732140) (lf 105015911276699) (lf 105015911276699)) (node (lf 1576312652513787934) (lf 131956697071716) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3277079) (lf 1044936279357980704) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 1080949679992406044) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 8412679167994082541622) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 6494019600652427411464) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260743) (lf 1044942878038360132) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 1071965575314260038) (lf 155653)) (node (lf 10625756950164884652048) (lf 7084324429206577840156) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 8486511180285328752694) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394278) (lf 828759097586614280) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1663115) (lf 3441021) (lf 1663115) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 125354795368476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124504285601153036) (lf 7896161332227578953792) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16108085422) (lf 999900281742016524) (lf 16108085422) (lf 16108085422))) (node (node (lf 7748434236364146507923) (lf 864791193341919286) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 1008923970718318632) (lf 132503030833297) (lf 132503030833297)) (node (lf 8191327264458147414166) (lf 963886875604074580) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121531562716496056) (lf 891813891356016662) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 85231410240267290920763402) (lf 1117009265149542484) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816283967642) (lf 8265096202707324796972) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967038111) (lf 131956831289446) (lf 14967038111) (lf 14967038111)) (node (lf 3244315) (lf 8560262115688654241824) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (node (lf 15100813457) (lf 8412535038512355262492) (lf 15100813457) (lf 15100813457)) (node (lf 15369674949) (lf 7896071256936496496698) (lf 15369674949) (lf 15369674949)) (node (lf 13282160193960349040680) (lf 5682263784414951669772) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7527046286980775231620) (lf 963856091224653852) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421238059478307651596) (lf 94565113888808) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449862223) (lf 8486511185782886891584) (lf 7449862223) (lf 7449862223)) (node (lf 16175177905) (lf 7010483405318030360596) (lf 16175177905) (lf 16175177905))) (node (node (lf 1745045) (lf 12214951990) (lf 1745045) (lf 1745045)) (node (lf 12550824099) (lf 15301640232) (lf 12550824099) (lf 12550824099)) (node (lf 15101272279) (lf 126458065109076) (lf 15101272279) (lf 15101272279)) (node (lf 17249018081) (lf 8560181045397803286550) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888236557) (lf 15033491552) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893667069982) (lf 123156845821996) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 17248821409) (lf 101166210834470) (lf 17248821409) (lf 17248821409)) (node (lf 3375401) (lf 1044936279760633894) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 1417349) (lf 8855301932278463594524) (lf 1417349) (lf 1417349)) (node (lf 127008023044291) (lf 8412670162993851039802) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133265261609034) (lf 6493929530858903093260) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1433759) (lf 105562444922920) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 954865381221548072) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 8265096220299510841420) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 8191048005539336503318) (lf 2023651) (lf 2023651))) (node (node (lf 14429905047) (lf 954868683179196480) (lf 14429905047) (lf 14429905047)) (node (lf 105015642841239) (lf 8855256905078282829868) (lf 105015642841239) (lf 105015642841239)) (node (lf 14966939803) (lf 9150621006130030886998) (lf 14966939803) (lf 14966939803)) (node (lf 3547567) (lf 7010510430214329516058) (lf 3547567) (lf 3547567))) (node (node (lf 88521223348365) (lf 15436144742) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 7822257256844736544822) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930430971973) (lf 7453151213295266594824) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260721) (lf 1071957877793341482) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652230) (lf 9150539909450900865052) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1777801) (lf 1026922976736215098) (lf 1777801) (lf 1777801)) (node (lf 16175177901) (lf 6272640659568023879692) (lf 16175177901) (lf 16175177901))) (node (node (lf 1319057) (lf 327691) (lf 1319057) (lf 1319057)) (node (lf 16040452263) (lf 954875276826345512) (lf 16040452263) (lf 16040452263)) (node (lf 972894631594852500) (lf 8486529206778466173004) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130791) (lf 6494019608349008805910) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416360585) (lf 1117004866834595916) (lf 12416360585) (lf 12416360585)) (node (lf 16711622839) (lf 8412580083304722071596) (lf 16711622839) (lf 16711622839)) (node (lf 1810637) (lf 15033253984) (lf 1810637) (lf 1810637)) (node (lf 3260687) (lf 828753601639006240) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 774704900767809564) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231119024) (lf 8855355989767643299894) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 108203214755541699262988326) (lf 6125039683181291503624) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473729) (lf 8191327243009885143088) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286731) (lf 3391821) (lf 1071975470918910040) (lf 286731)) (node (lf 10805829789) (lf 8264916049926136627228) (lf 10805829789) (lf 10805829789)) (node (lf 46734412128261) (lf 8486529194683838267446) (lf 46734412128261) (lf 46734412128261)) (node (lf 9076870067985174806694) (lf 909828288926007304) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 783720904639398026) (lf 10469851164) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15906480331) (lf 954868681233039424) (lf 15906480331) (lf 15906480331)) (node (lf 62129856913457) (lf 8781695091172493295628) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1243039678052057092) (lf 963870384875814966) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1080961229026328720) (lf 1117010363385823272) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1777753) (lf 8486511196778003169364) (lf 1777753) (lf 1777753)) (node (lf 1007725) (lf 1071957876451164182) (lf 1007725) (lf 1007725))) (node (node (lf 87421711769747) (lf 1008923973335646294) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362575917) (lf 9150539918246993887276) (lf 4362575917) (lf 4362575917)) (node (lf 53332555800609) (lf 16643981418) (lf 53332555800609) (lf 53332555800609)) (node (lf 3490077) (lf 7305676356389798494246) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 2886000675) (lf 8264979100320919928860) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 864793390150582330) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257893) (lf 6493920523659648335884) (lf 15638257893) (lf 15638257893))) (node (node (lf 253963) (lf 1080949681536499740) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 837769590141796392) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079629) (lf 8486529200181396406336) (lf 16175079629) (lf 16175079629)) (node (lf 17248952497) (lf 828753600833699860) (lf 17248952497) (lf 17248952497))) (node (node (lf 14295408773) (lf 963872583899070522) (lf 14295408773) (lf 14295408773)) (node (lf 12349489300) (lf 15435874344) (lf 12349489300) (lf 12349489300)) (node (lf 15101272277) (lf 9150666041026793046100) (lf 15101272277) (lf 15101272277)) (node (lf 17248821441) (lf 8560262110191096102934) (lf 17248821441) (lf 17248821441))) (node (node (lf 33537319477269) (lf 125353654567012) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115691405471) (lf 125355869110316) (lf 106115691405471) (lf 106115691405471)) (node (lf 7181475939) (lf 855780694075883568) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 7969849215037097885734) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 13221601413) (lf 13221601413)) (node (lf 125355869618308) (lf 7896125283639350624284) (lf 125355869618308) (lf 125355869618308)) (node (lf 13356277897) (lf 116560715481146) (lf 13356277897) (lf 13356277897)) (node (lf 7584194667) (lf 8559964867118130970636) (lf 7584194667) (lf 7584194667))) (node (node (lf 2214731789) (lf 117656804573224) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 1080966172666970152) (lf 7449468971) (lf 7449468971)) (node (lf 1728707) (lf 9150539935839179931724) (lf 1728707) (lf 1728707)) (node (lf 1859763) (lf 6493974572352735019030) (lf 1859763) (lf 1859763))) (node (node (lf 10134659209) (lf 1080969473014235200) (lf 10134659209) (lf 10134659209)) (node (lf 135801968320663) (lf 7822257251347178405932) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060556288154) (lf 9150666042126304673878) (lf 122060556288154) (lf 122060556288154)) (node (lf 3227913) (lf 8560036932408750424090) (lf 3227913) (lf 3227913))) (node (node (lf 990879889489084564) (lf 136348770959466) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806208975238779502624) (lf 102266795671606) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 13134604257418583777348) (lf 6272568599774962565128) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3424567) (lf 855785096081817648) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188972292462395396) (lf 3375481) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 57727112241161) (lf 8486466129995403804700) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829174317131) (lf 126456320278586) (lf 58829174317131) (lf 58829174317131)) (node (lf 1080994217999302828) (lf 7305658327697637818380) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1812111379) (lf 864785690750451719) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622121) (lf 112157300195368) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232775721031) (lf 125358016593996) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781943) (lf 8560054944608236683286) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563942537) (lf 13691347020) (lf 14563942537) (lf 14563942537)) (node (lf 16711688377) (lf 9150449846254446313516) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 8855473108646722584676) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 6494019613846566944800) (lf 3195157) (lf 3195157))) (node (node (lf 10805829783) (lf 918820090991149084) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 8412670160794827784246) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 8560009900915381501960) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178821) (lf 891817192172601406) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 7969876249829001691198) (lf 548899)) (node (lf 15100813471) (lf 8855211860285916020764) (lf 15100813471) (lf 15100813471)) (node (lf 13758931139) (lf 8855473083357955145782) (lf 13758931139) (lf 13758931139)) (node (lf 57731273498665) (lf 1071957875511640072) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 95118293082253) (lf 774704907143184412) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 837764092583575592) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 8265105220901695832128) (lf 14832738445) (lf 14832738445)) (node (lf 1657386792527921200) (lf 7231799298206673846292) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 14295408787) (lf 1035927979182309430) (lf 14295408787) (lf 14295408787)) (node (lf 3959873587) (lf 123152416636968) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 123159530176596) (lf 66526963769429) (lf 66526963769429)) (node (lf 892989) (lf 8191210135125922136086) (lf 892989) (lf 892989))) (node (node (lf 10537361555) (lf 1080981567642140758) (lf 10537361555) (lf 10537361555)) (node (lf 35738356244535) (lf 8855401020266358947884) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401323098144) (lf 666609718919331852) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3244321) (lf 7969786164642314584102) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1859747) (lf 102265050841116) (lf 1859747) (lf 1859747)) (node (lf 12027664488512300269574) (lf 7822338323837052616762) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803301) (lf 7305577262904345001996) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1187979) (lf 10470088732) (lf 1187979) (lf 1187979)) (node (lf 11879686285) (lf 1008906378532012072) (lf 11879686285) (lf 11879686285)) (node (lf 1974417) (lf 1035933474525855808) (lf 1974417) (lf 1974417)) (node (lf 974947) (lf 6494019607249497178132) (lf 974947) (lf 974947))) (node (node (lf 10256777044238822162438) (lf 1035930178205564986) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11437512784544503578646) (lf 16107044904) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950553) (lf 8486511197877514797142) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 6272613645666841002010) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736280084) (lf 15301640199) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015911309471) (lf 1080958476085968940) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789635) (lf 5534653800828964536328) (lf 15369789635) (lf 15369789635)) (node (lf 3375405) (lf 828759099868315690) (lf 3375405) (lf 3375405)))) (node (node (node (lf 73735) (lf 3260783) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 8855355975473992138780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564253833) (lf 8855401027962940342330) (lf 14564253833) (lf 14564253833)) (node (lf 7584194661) (lf 6493947545257412608012) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288604689) (lf 125353654517800) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 963875879145439272) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 963882477557563468) (lf 48933972254741) (lf 48933972254741)) (node (lf 958565) (lf 7305631311597431685142) (lf 958565) (lf 958565))) (node (node (lf 12416458903) (lf 12886040640) (lf 12416458903) (lf 12416458903)) (node (lf 9076626847213796245654) (lf 837764095804915756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 8855464099248444571744) (lf 6510321749) (lf 6510321749)) (node (lf 3178765) (lf 828759098794573850) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 1117024658312331376) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 8265006136212335362102) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676933) (lf 7231799291609604079624) (lf 15906676933) (lf 15906676933)) (node (lf 3522875) (lf 972878686393663536) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138699) (lf 3473785) (lf 1138699) (lf 1138699)) (node (lf 1333122667058085896) (lf 8412724189696705167388) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 13758980291) (lf 136351925076026) (lf 13758980291) (lf 13758980291)) (node (lf 62129856929839) (lf 828755799320117260) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10403094675) (lf 94567328989228) (lf 10403094675) (lf 10403094675)) (node (lf 35737416572945) (lf 963886874261880872) (lf 35737416572945) (lf 35737416572945)) (node (lf 122610110881943) (lf 126457528238156) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693419988264583272) (lf 7231916392896497319958) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 972865490509791368) (lf 1026937272333533268) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 94905178124558541550665754) (lf 8265060173910305767468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 1117018059967381604) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 855785095008075808) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 1026906483658653724) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 9150539923744552026166) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 7305658325498614562824) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162439) (lf 1044939579503476798) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 8781623061066245931070) (lf 1204357)) (node (lf 106113677893777) (lf 7084369465202851627036) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311491) (lf 131953610063926) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 8191210127429340741640) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 6346382602072256233604) (lf 864776899690758172) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538124898317) (lf 963864884028997672) (lf 33538124898317) (lf 33538124898317)) (node (lf 6375989323) (lf 8855401031261475225664) (lf 6375989323) (lf 6375989323)) (node (lf 17248952559) (lf 828747003763834900) (lf 17248952559) (lf 17248952559))) (node (node (lf 1286293) (lf 1116992772206690358) (lf 1286293) (lf 1286293)) (node (lf 1466515) (lf 1035953265466703912) (lf 1466515) (lf 1466515)) (node (lf 14564384981) (lf 125358553464916) (lf 14564384981) (lf 14564384981)) (node (lf 2105565) (lf 7969876227838769135638) (lf 2105565) (lf 2105565))) (node (node (lf 12550627475) (lf 123154631311456) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148527) (lf 8486511174787770613804) (lf 34638576148527) (lf 34638576148527)) (node (lf 17248821471) (lf 101164466003980) (lf 17248821471) (lf 17248821471)) (node (lf 3227943) (lf 891813892429758502) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 8265006121918684200988) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 918836585679126586) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465828) (lf 8559955859918876213260) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1302667) (lf 94567328481320) (lf 1302667) (lf 1302667)) (node (lf 1062946280693907596) (lf 1080963973643681832) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 12885770304) (lf 5839167571) (lf 5839167571)) (node (lf 1007699) (lf 8781695095570539806740) (lf 1007699) (lf 1007699))) (node (node (lf 12282159251) (lf 1116994971498381370) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091735) (lf 7527091331768779194412) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967087315) (lf 8855464093750886432854) (lf 14967087315) (lf 14967087315)) (node (lf 3350935) (lf 8560009910810986151962) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397525) (lf 126453166194790) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144299262110) (lf 131952938975276) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1876069) (lf 8190984947447971807240) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 909828291207708714) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1122439) (lf 3408241) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 8412670146501176623132) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613961) (lf 1008908578226700346) (lf 1613961) (lf 1613961)) (node (lf 7315693613) (lf 828750301761896460) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187981) (lf 131950455947304) (lf 1187981) (lf 1187981)) (node (lf 11745452199) (lf 105560230330408) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400518164) (lf 1008918473831350348) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147479) (lf 8781370837496880168982) (lf 8121147479) (lf 8121147479))) (node (node (lf 14564139159) (lf 112157300195339) (lf 14564139159) (lf 14564139159)) (node (lf 1515703) (lf 7527136367765052981292) (lf 1515703) (lf 1515703)) (node (lf 6241820701) (lf 9150621011627589025888) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 1071957876719599642) (lf 3293453) (lf 3293453))) (node (node (lf 6375612447) (lf 16643981319) (lf 6375612447) (lf 6375612447)) (node (lf 141300197695665) (lf 7896125297933001785398) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029942616103) (lf 8781325793804024987656) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 7969849220534656024624) (lf 3350935) (lf 3350935)))) (node (node (node (lf 614411) (lf 3219847) (lf 614411) (lf 614411)) (node (lf 58827831894059) (lf 9150593952646429409308) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551710733) (lf 918839884214009920) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503521126143398363182) (lf 828759097855049740) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013723795) (lf 11543085063) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491159056) (lf 116555346772008) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804653068487) (lf 9150666036628746534988) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775456473) (lf 8560081966206000955414) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 972878685320413320) (lf 116557561544788) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015911211163) (lf 8855355984270085161004) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393488019486) (lf 136354743648356) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293463) (lf 1071957877122252832) (lf 3293463) (lf 3293463))) (node (node (lf 14966841503) (lf 1116978477548240924) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 8855401025763917086774) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 828755799051681800) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293511) (lf 1071964475802632260) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 1044946176573243466) (lf 286725)) (node (lf 10625756967207516225564) (lf 7527046286976412385308) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8338874188302428700867) (lf 8855446061760190873654) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8781695141208057757862) (lf 855785093397463048) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 8855473069064303984668) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124504285601103884) (lf 8265096213702441074752) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 131957436235950) (lf 1044936278015803404) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1220629) (lf 918834388870463542) (lf 1220629) (lf 1220629)) (node (lf 132504104607889) (lf 1026938369496236072) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061571222) (lf 8855401042256591503444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058409375531192) (lf 972878684648833046) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10404098780955983101962) (lf 14228185172) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4362575931) (lf 8486457131592242069548) (lf 4362575931) (lf 4362575931)) (node (lf 123160269340830) (lf 136354877866086) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277083) (lf 8781695102167609573408) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 15101075617) (lf 100066027552796) (lf 15101075617) (lf 15101075617)) (node (lf 14295801989) (lf 8265006138411358617658) (lf 14295801989) (lf 14295801989)) (node (lf 13282196226605860028456) (lf 5903624713299868942348) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 253969) (lf 1008892087766876188) (lf 253969) (lf 253969)) (node (lf 11068532865973856059404) (lf 1080958476085461032) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1843405) (lf 1008911876761583680) (lf 1843405) (lf 1843405)) (node (lf 17248952553) (lf 7305631310497920057364) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537312389) (lf 864793392365174842) (lf 10537312389) (lf 10537312389)) (node (lf 12550824083) (lf 126450951569448) (lf 12550824083) (lf 12550824083)) (node (lf 16711885015) (lf 1080980466318524500) (lf 16711885015) (lf 16711885015)) (node (lf 17249018049) (lf 8781541974282720559126) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129505521691) (lf 15033171979) (lf 51129505521691) (lf 51129505521691)) (node (lf 11732412989545260630046) (lf 1026915280154820652) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9445746397716005191840) (lf 101166479220778) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424553) (lf 1071957877524906022) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122437) (lf 3359083) (lf 1122437) (lf 1122437)) (node (lf 1876141) (lf 9150449837458353291292) (lf 1876141) (lf 1876141)) (node (lf 1035945575395639430) (lf 954865382698156090) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 109412288176133265261609002) (lf 7010438364923710062604) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 783713206245867654) (lf 112159246352424) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 7449485359) (lf 963872580610506792) (lf 7449485359) (lf 7449485359)) (node (lf 1761491) (lf 8412670172889455689804) (lf 1761491) (lf 1761491)) (node (lf 2023635) (lf 8559982887014198624278) (lf 2023635) (lf 2023635))) (node (node (lf 118209782145171) (lf 963875882433953856) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 100067101294636) (lf 105015642742935) (lf 105015642742935)) (node (lf 14161633435) (lf 126458199326806) (lf 14161633435) (lf 14161633435)) (node (lf 3383707) (lf 7231871359099246788634) (lf 3383707) (lf 3383707))) (node (node (lf 121506840682645) (lf 15435874315) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738221944865) (lf 8264979114614571089974) (lf 35738221944865) (lf 35738221944865)) (node (lf 107598678076773038304280644) (lf 8191020976244990836744) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 8781541985277836836906) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061023700435124228) (lf 3391859) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8486322024707295297670) (lf 116558702215196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1908873) (lf 8855464078357723643962) (lf 1908873) (lf 1908873)) (node (lf 15906676941) (lf 6494001588452941152268) (lf 15906676941) (lf 15906676941))) (node (node (lf 1450129) (lf 1138728) (lf 1450129) (lf 1450129)) (node (lf 16040583343) (lf 963882476215304232) (lf 16040583343) (lf 16040583343)) (node (lf 990909030104334484) (lf 1026932872340865100) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130775) (lf 828755799991205910) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563844233) (lf 1117004867103031372) (lf 14563844233) (lf 14563844233)) (node (lf 1581241) (lf 8486367059599694495788) (lf 1581241) (lf 1581241)) (node (lf 1810589) (lf 131956428636256) (lf 1810589) (lf 1810589)) (node (lf 3293455) (lf 7453232291282698944544) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 819740897712603164) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620231119008) (lf 112162400469046) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108608643271) (lf 6493974564656153624584) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506497) (lf 8560262124484747264048) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548875) (lf 3457357) (lf 1044957171689521246) (lf 548875)) (node (lf 106113677910173) (lf 8412490002516081475612) (lf 106113677910173) (lf 106113677910173)) (node (lf 11953868503918561476612) (lf 1026920777712959542) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1908841) (lf 972878683709308936) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 85771235328007) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837765199746654346) (lf 131951865233436) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13758980237) (lf 8855392024062220468288) (lf 13758980237) (lf 13758980237)) (node (lf 1657386792662171752) (lf 5903633724897170210836) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1243039678521843716) (lf 1008906378532012043) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 8855301943827497320592) (lf 14362001448) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287348821) (lf 1008922871877861460) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007709) (lf 7231979443291280621590) (lf 1007709) (lf 1007709))) (node (node (lf 102815008792731) (lf 1035945571099918422) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362575901) (lf 116559775957036) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348696) (lf 136355548954736) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522845) (lf 8560054953404329705510) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 8412553052910864777244) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 8855301948771138011194) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136905372803303) (lf 828743704692031500) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 647199) (lf 1080949679992307723) (lf 647199) (lf 647199)) (node (lf 11611234445) (lf 918834384642424872) (lf 11611234445) (lf 11611234445)) (node (lf 16174915729) (lf 1026926275271098432) (lf 16174915729) (lf 16174915729)) (node (lf 9445818464107210014896) (lf 7305658332095684329492) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1237015) (lf 963872584167505978) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 131948912394280) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 131955623329876) (lf 15101272277) (lf 15101272277)) (node (lf 1157561459784024256) (lf 8781623039076013375510) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 33537319477261) (lf 1080989263955099748) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115691372719) (lf 1035922479409578028) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778806307) (lf 1044931878828441648) (lf 6778806307) (lf 6778806307)) (node (lf 3244331) (lf 8560145025396877279270) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1220741) (lf 3506539) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 8265060165114212745244) (lf 1368103) (lf 1368103)) (node (lf 1777863) (lf 8265105217603160948794) (lf 1777863) (lf 1777863)) (node (lf 7315742821) (lf 8781325796003048243212) (lf 7315742821) (lf 7315742821))) (node (node (lf 3288473613) (lf 117657073008680) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 12482723880) (lf 4228243495) (lf 4228243495)) (node (lf 1728659) (lf 116561923440716) (lf 1728659) (lf 1728659)) (node (lf 1728691) (lf 828750302432985110) (lf 1728691) (lf 1728691))) (node (node (lf 12416376981) (lf 1116998270033264704) (lf 12416376981) (lf 12416376981)) (node (lf 7010591510958326464662) (lf 8264979109117012951084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120960373571738) (lf 131955757547606) (lf 120960373571738) (lf 120960373571738)) (node (lf 3260681) (lf 8781397861293667696666) (lf 3260681) (lf 3260681))) (node (node (lf 990879889489084556) (lf 1106026) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1441187618913386528) (lf 7527136373262611120182) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15369789637) (lf 6493929528659879837704) (lf 15369789637) (lf 15369789637)) (node (lf 3522871) (lf 882806693846089776) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1188972292932182022) (lf 3408249) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 57727649128457) (lf 8855401011470265925660) (lf 57727649128457) (lf 57727649128457)) (node (lf 12175202411205714526218) (lf 1080966172667363386) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1957999) (lf 7453232280287582666764) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 864785690750451723) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605737) (lf 1080976068271767592) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775720983) (lf 1035940071595622476) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577650871) (lf 8781415873493153955862) (lf 16577650871) (lf 16577650871))) (node (node (lf 14564139169) (lf 963886877550231636) (lf 14564139169) (lf 14564139169)) (node (lf 1531963) (lf 105564659515436) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 9150621013826612281444) (lf 14832804045) (lf 14832804045)) (node (lf 3227925) (lf 828755800662294560) (lf 3227925) (lf 3227925))) (node (node (lf 12819112095) (lf 954848888546983964) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 8486457137089800208438) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 6272640657369000624136) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195205) (lf 909831590682116158) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 7969885257028256448574) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 9150359765465805717532) (lf 10805813393) (lf 10805813393)) (node (lf 14295802051) (lf 126456051843126) (lf 14295802051) (lf 14295802051)) (node (lf 66528037642343) (lf 7305766411889671651336) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293049477) (lf 819740903148535836) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538393350187) (lf 864785690750451752) (lf 33538393350187) (lf 33538393350187)) (node (lf 15906480269) (lf 8412679173491640680512) (lf 15906480269) (lf 15906480269)) (node (lf 16175194349) (lf 7305586274501646270484) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537312403) (lf 100064887128118) (lf 10537312403) (lf 10537312403)) (node (lf 1499315) (lf 1080987063388209192) (lf 1499315) (lf 1499315)) (node (lf 1549291054346977364) (lf 1026937270387376212) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 761917) (lf 8560145016600784257046) (lf 761917) (lf 761917))) (node (node (lf 12550643867) (lf 1117010364392734806) (lf 12550643867) (lf 12550643867)) (node (lf 35738356244527) (lf 9150548925446248644652) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321437) (lf 720652914447876108) (lf 15101321437) (lf 15101321437)) (node (lf 3277089) (lf 8781442903887011250214) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3424613) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 7527136358968959959068) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106338197510) (lf 8265060181606887161914) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145189) (lf 7453151215494289850380) (lf 16175145189) (lf 16175145189))) (node (node (lf 1187975) (lf 10469212171) (lf 1187975) (lf 1187975)) (node (lf 15906250925) (lf 1026920777309929512) (lf 15906250925) (lf 15906250925)) (node (lf 16175079569) (lf 8855473088855513284672) (lf 16175079569) (lf 16175079569)) (node (lf 974931) (lf 7969759133148945661972) (lf 974931) (lf 974931))) (node (node (lf 10256777044239291965446) (lf 102263910383674) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107957927) (lf 16643981352) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843417) (lf 1008923971389489238) (lf 1843417) (lf 1843417)) (node (lf 3252619) (lf 828750302701420570) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280076) (lf 15301927012) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7084410014100092207262) (lf 1116987273641803820) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789603) (lf 6124949611188743929864) (lf 15369789603) (lf 15369789603)) (node (lf 3391789) (lf 7010555475006696325162) (lf 3391789) (lf 3391789)))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 88859811120685952419553286) (lf 112160655638556) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15637995657) (lf 9150548933142830039098) (lf 15637995657) (lf 15637995657)) (node (lf 7584194637) (lf 828747003226963980) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731940489) (lf 126452897726504) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 1008911876090232872) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632900) (lf 8855401037858544992332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958549) (lf 7969714098252183502870) (lf 958549) (lf 958549))) (node (node (lf 14563942551) (lf 954875280248963148) (lf 14563942551) (lf 14563942551)) (node (lf 9076653869361651826838) (lf 8855274919476792344620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 125359358771296) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 855785094605422618) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 16107233392) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 8412580088802280210486) (lf 141300197744817) (lf 141300197744817)) (node (lf 1062977070778040516) (lf 7305586267904576503816) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162431) (lf 999900284157935664) (lf 3162431) (lf 3162431)))) (node (node (node (lf 106507) (lf 3506553) (lf 106507) (lf 106507)) (node (lf 1333122667527872520) (lf 8486511165991677591580) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 112163810721930) (lf 7822338327135587500096) (lf 112163810721930) (lf 112163810721930)) (node (lf 13503521126143666995246) (lf 7453250294686092181516) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12013707411) (lf 1080958477629521964) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446953) (lf 1008922871206674472) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441649815) (lf 1080976068272013388) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693419988264583256) (lf 7305703369191469744150) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 972878685320429716) (lf 1035944471588290644) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 94905178115550791936065562) (lf 8412634126500250615852) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690001951) (lf 15301689444) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211543) (lf 891813892027105312) (lf 3211543) (lf 3211543))) (node (node (lf 14966579355) (lf 1035913683047612444) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 116560447045686) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 7453232278088559411208) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211591) (lf 1071961177267748926) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 8781695118660283990078) (lf 1597573)) (node (lf 123705863938193) (lf 7527091322972686172188) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377182403) (lf 136351656640566) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454227497) (lf 8781541966586139164680) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7526974222789667537028) (lf 918820095219302428) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068316686594672508940) (lf 1008900880973791272) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7449731147) (lf 9150548936441364922432) (lf 7449731147) (lf 7449731147)) (node (lf 141303419363505) (lf 7010456383720266088468) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14295474325) (lf 1116992772475125814) (lf 14295474325) (lf 14295474325)) (node (lf 12550856883) (lf 125351439925288) (lf 12550856883) (lf 12550856883)) (node (lf 14564384981) (lf 1035944469642133588) (lf 14564384981) (lf 14564384981)) (node (lf 1941725) (lf 8560172038198548529174) (lf 1941725) (lf 1941725))) (node (node (lf 6862900449933387776138) (lf 1080987063388209163) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576148511) (lf 1008900881645305900) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321377) (lf 1044912087619141644) (lf 15101321377) (lf 15101321377)) (node (lf 3260711) (lf 909828290939273254) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3359079) (lf 4630618117) (lf 4630618117)) (node (lf 1417379) (lf 8412580074508629049372) (lf 1417379) (lf 1417379)) (node (lf 14430036163) (lf 112162668904506) (lf 14430036163) (lf 14430036163)) (node (lf 59930565173291) (lf 8781316788803793485836) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1433739) (lf 100064886702120) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 1116992771199516712) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 9150666030031676768320) (lf 14430150867) (lf 14430150867)) (node (lf 811091) (lf 5903651740395191353366) (lf 811091) (lf 811091))) (node (node (lf 14429642899) (lf 12483354682) (lf 14429642899) (lf 14429642899)) (node (lf 101717107859607) (lf 7822239236948668891180) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967087307) (lf 9150611998930776129622) (lf 14967087307) (lf 14967087307)) (node (lf 3449251) (lf 6272640667264605274138) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397517) (lf 1080990363735162982) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144030826654) (lf 136350985551916) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 59930430972003) (lf 8559919828922833928200) (lf 59930430972003) (lf 59930430972003)) (node (lf 3522861) (lf 972878685991010346) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1237127) (lf 3441009) (lf 1237127) (lf 1237127)) (node (lf 819750800901554310) (lf 8486457122796149047324) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638143173) (lf 8855446063959214129210) (lf 15638143173) (lf 15638143173)) (node (lf 7315497005) (lf 7010483400919983849484) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456905) (lf 131950724382760) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 1080969471201902632) (lf 12819226795) (lf 12819226795)) (node (lf 121510330785941) (lf 8855446073854818779212) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147447) (lf 828753600967917590) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805747849) (lf 112159515033676) (lf 10805747849) (lf 10805747849)) (node (lf 16711622839) (lf 7822284272944942678060) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 126458870415456) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 8191210137324945391642) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 16644104312) (lf 2080595991) (lf 2080595991)) (node (lf 141300197695649) (lf 8265060179407863906358) (lf 141300197695649) (lf 141300197695649)) (node (lf 57731273252903) (lf 7010456377123196321800) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375425) (lf 7969885249331675054128) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155211) (lf 3375485) (lf 1155211) (lf 1155211)) (node (lf 58827831861283) (lf 123155772080156) (lf 58827831861283) (lf 58827831861283)) (node (lf 51132458639373) (lf 8855355995265201438784) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507192058031) (lf 8560081960708442816524) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 11543085067) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 1080980466318344232) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976533143) (lf 131955086458956) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153058410315186392) (lf 8781442895090918227990) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1269787) (lf 1080980467862077524) (lf 1269787) (lf 1269787)) (node (lf 104466155454634) (lf 9150503889449974857772) (lf 104466155454634) (lf 104466155454634)) (node (lf 1576312102153994270) (lf 1080990361923174502) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3326231) (lf 7969885240535582031904) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 10469310492) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 9150548930943806783542) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 7231889363602151653384) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342663) (lf 972886383511928902) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 999917876880851032) (lf 548869)) (node (lf 10625756967207516225552) (lf 7822194192156302082076) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1613893) (lf 9150593966940080570422) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 882806691161735176) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (node (lf 102815948431523) (lf 126454307012636) (lf 102815948431523) (lf 102815948431523)) (node (lf 13758980293) (lf 8412670166292385923136) (lf 13758980293) (lf 13758980293)) (node (lf 16040902830) (lf 1071957875780075532) (lf 16040902830) (lf 16040902830))) (node (node (lf 1243008891726479364) (lf 954863185621057590) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 864788446912544912) (lf 1035945568885194792) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076770979996205891734) (lf 117661971955796) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007723) (lf 999900282413105174) (lf 1007723) (lf 1007723))) (node (node (lf 10404224882845128286218) (lf 14227767307) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094124077) (lf 954857686116761644) (lf 4094124077) (lf 4094124077)) (node (lf 1843297) (lf 1117024657037197418) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 828755801064947750) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 8265006124671624773776) (lf 7084387479601361141788) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369543813) (lf 8412580091001303466042) (lf 15369543813) (lf 15369543813)) (node (lf 132506789404901) (lf 6124985642184786214924) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 385041) (lf 1026906486007955484) (lf 385041) (lf 385041)) (node (lf 11068532865974057410572) (lf 1116987273641295912) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1974477) (lf 8855446067257749012544) (lf 1974477) (lf 1974477)) (node (lf 141303419314353) (lf 6272640663966070390804) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 117108525670533) (lf 954865384644313146) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466517) (lf 1080990361923141672) (lf 1466517) (lf 1466517)) (node (lf 1777879) (lf 1117009263874359380) (lf 1777879) (lf 1777879)) (node (lf 17248952545) (lf 8560199059796312801302) (lf 17248952545) (lf 17248952545))) (node (node (lf 15944730714125) (lf 15033524320) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405495) (lf 8855464070661142249516) (lf 106115691405495) (lf 106115691405495)) (node (lf 1859683) (lf 101166881873968) (lf 1859683) (lf 1859683)) (node (lf 3457321) (lf 7305766428382346068006) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000375941) (lf 3391851) (lf 10000375941) (lf 10000375941)) (node (lf 15369347205) (lf 105563585773596) (lf 15369347205) (lf 15369347205)) (node (lf 1630405) (lf 8855392020763685584954) (lf 1630405) (lf 1630405)) (node (lf 109412288167125515646877738) (lf 7231799293808627335180) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1187857) (lf 116557292929064) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 1008908577555300392) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 954875278302806092) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 8781343815899115896854) (lf 2023603) (lf 2023603))) (node (node (lf 7896026205551422750854) (lf 105562445267008) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 7084387488397454164012) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060556353738) (lf 1080981565830152278) (lf 122060556353738) (lf 122060556353738)) (node (lf 3178761) (lf 7305658335394219212826) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682637) (lf 15436177510) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441187619047702576) (lf 8412553067204515938358) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13134604257418583777378) (lf 8559955857719852957704) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3359031) (lf 8560199070791429079082) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188959098322862084) (lf 3506547) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26940786663433) (lf 8265105201110486532124) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044953874094915720) (lf 9150611983537613340730) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15906676909) (lf 828753600296828940) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 819749699509993516) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 1008918473160097832) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990910679573102740) (lf 8855464088253328293964) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16712130743) (lf 7010528442413815775254) (lf 16712130743) (lf 16712130743))) (node (node (lf 14564139157) (lf 13691314252) (lf 14564139157) (lf 14564139157)) (node (lf 16711688377) (lf 864785693569187884) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 136354475212896) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 7969741125347505913888) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 837755296490520604) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231053472) (lf 7896161326730020814902) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 128108608643239) (lf 828750301493461000) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522881) (lf 8781695110963702595632) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 1071978769453793374) (lf 286739)) (node (lf 123705863954589) (lf 8486276978811053899804) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953940561512599404548) (lf 8855464076158700388406) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129454243941) (lf 999900281473581064) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000833945388945089052676) (lf 9329000455) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837764100167843978) (lf 136349911810076) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 112713566560397) (lf 9150539929242110165056) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992432) (lf 6493929535256949604372) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10537312403) (lf 1008906381418037302) (lf 10537312403) (lf 10537312403)) (node (lf 1080969475564880016) (lf 1026943867054456872) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526426882133) (lf 8855446078252865290324) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007677) (lf 7305766419586253045782) (lf 1007677) (lf 1007677))) (node (node (lf 10671595675) (lf 117657073172566) (lf 10671595675) (lf 10671595675)) (node (lf 4094009373) (lf 8265105209906579554348) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517664) (lf 792708309462679560) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178785) (lf 8781415882289246978086) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3539297) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 837755299711893532) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 9150449853951027707962) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 7010429357724455305228) (lf 16175145191) (lf 16175145191))) (node (node (lf 647215) (lf 1080949681804935196) (lf 647215) (lf 647215)) (node (lf 15906218155) (lf 954863182198259752) (lf 15906218155) (lf 15906218155)) (node (lf 1974497) (lf 8855464081656258527296) (lf 1974497) (lf 1974497)) (node (lf 958515) (lf 7453232284685629177876) (lf 958515) (lf 958515))) (node (node (lf 10256632915856606773254) (lf 1008908580441292858) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 868392) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777877) (lf 136353669906516) (lf 1777877) (lf 1777877)) (node (lf 3162371) (lf 8781650060673777647638) (lf 3162371) (lf 3162371))) (node (node (lf 51129505521677) (lf 1080989264223535204) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691372703) (lf 8855473077860397006892) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181492323) (lf 127555697860712) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 8781505954281794551846) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 56628540153895) (lf 8412634117704157593628) (lf 56628540153895) (lf 56628540153895)) (node (lf 1908935) (lf 8412679170193105797178) (lf 1908935) (lf 1908935)) (node (lf 7315742797) (lf 6125012663782550487052) (lf 7315742797) (lf 7315742797))) (node (node (lf 2214731785) (lf 125353386082344) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 918839882200645672) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 8265105227498765598796) (lf 1744981) (lf 1744981)) (node (lf 135255098540210) (lf 7010483406417541988374) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14563860629) (lf 12886007872) (lf 14563860629) (lf 14563860629)) (node (lf 9076653869361651925158) (lf 8412553061706957799468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122059885199514) (lf 136353804124246) (lf 122059885199514) (lf 122059885199514)) (node (lf 3293449) (lf 6494019610548032061466) (lf 3293449) (lf 3293449))) (node (node (lf 990878240020267148) (lf 868363) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691389105) (lf 7822284278442500816950) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906709733) (lf 828744803935240200) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 891813893100847152) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122437) (lf 3424633) (lf 1122437) (lf 1122437)) (node (lf 1333091880732508168) (lf 9150548916650155622428) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 99740291179273090748661770) (lf 12483117114) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 8560036924712169029644) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5570256915) (lf 954857688062918700) (lf 5570256915) (lf 5570256915)) (node (lf 62125695672361) (lf 1117004865827602472) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 8855473095452583051340) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 828759098526138390) (lf 2039929) (lf 2039929))) (node (node (lf 14564139145) (lf 1008922873824018516) (lf 14564139145) (lf 14564139145)) (node (lf 34638576050203) (lf 7822338316140471222316) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 126459138850916) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 828759099197227040) (lf 3277077) (lf 3277077))) (node (node (lf 14966595743) (lf 963856087935942684) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 954863183674900534) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288167) (lf 6494001586253917896712) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227973) (lf 972881985465417790) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 8191246185913173721150) (lf 1106053)) (node (lf 12953329821) (lf 94568469331996) (lf 12953329821) (lf 12953329821)) (node (lf 15369543875) (lf 1080963973644107830) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243881) (lf 7453340364479616499720) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 112710479093893) (lf 819740903416971292) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 918828887084204072) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 8486466149786613104704) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194345) (lf 8781325800401094754324) (lf 16175194345) (lf 16175194345))) (node (node (lf 117108525670547) (lf 1080963973643681803) (lf 117108525670547) (lf 117108525670547)) (node (lf 1532083) (lf 1117015860944044072) (lf 1532083) (lf 1532083)) (node (lf 1549304248486510676) (lf 8855464092651374805076) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 14020074998952721350716) (lf 8781505945485701529622) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 102815008776339) (lf 14362402902) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356211759) (lf 117659287601196) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321433) (lf 747674511809495052) (lf 15101321433) (lf 15101321433)) (node (lf 3162407) (lf 855785095410728998) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 7822284264148849655836) (lf 12013854883) (lf 12013854883)) (node (lf 12027736550504384708614) (lf 8412634134196832010298) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016101) (lf 7969660049559096819724) (lf 16712016101) (lf 16712016101))) (node (node (lf 1302673) (lf 10470121500) (lf 1302673) (lf 1302673)) (node (lf 130304007577741) (lf 1035927976698888232) (lf 130304007577741) (lf 130304007577741)) (node (lf 131956429389968) (lf 126456722931776) (lf 131956429389968) (lf 131956429389968)) (node (lf 974899) (lf 8560081965106489327636) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279781031942) (lf 1080966172666970123) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 6863008545114027376684) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950553) (lf 8855446079352376918102) (lf 16711950553) (lf 16711950553)) (node (lf 3285391) (lf 7010483408616565243930) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663780156267462668) (lf 15301640203) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864796144299327662) (lf 11543593004) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15504007363) (lf 6493884492663606050824) (lf 15504007363) (lf 15504007363)) (node (lf 3440941) (lf 7453277332776530870314) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 7896161312436369653788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1777861) (lf 117660227125306) (lf 1777861) (lf 1777861)) (node (lf 7584194605) (lf 7010456379322219577356) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715085) (lf 126453166161960) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 1026926274868150312) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400632852) (lf 117661435084876) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 8191075027137100775446) (lf 2023543) (lf 2023543))) (node (node (lf 12416376969) (lf 954875280517398604) (lf 12416376969) (lf 12416376969)) (node (lf 9076653868811560468630) (lf 9150422824656682041388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 1035951066711900256) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 909828290133966874) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 16107044875) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744801) (lf 105565330604086) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 7453160220494521352200) (lf 1892455) (lf 1892455)) (node (lf 3244351) (lf 1044936280431722544) (lf 3244351) (lf 3244351)))) (node (node (node (lf 221195) (lf 3539321) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 1008892085552283676) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 8265060184905422045248) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 7969759128750899150860) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 1080958477897957420) (lf 14161191059) (lf 14161191059)) (node (lf 91880723694654925561987088) (lf 1026937269984591912) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122609976631495) (lf 1117004865827848268) (lf 122609976631495) (lf 122609976631495)) (node (lf 1693419988130267224) (lf 7969786155846221561878) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 972878684649324680) (lf 116557293109332) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 94905178124557991190806554) (lf 8486421102795223040044) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12913153249393488019486) (lf 9150666049822886068324) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227927) (lf 972878685319921696) (lf 3227927) (lf 3227927))) (node (node (lf 12819095703) (lf 85769020833820) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 8265105215404137693238) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 8781397851398063046664) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227975) (lf 999906881764573252) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3342681) (lf 1138823) (lf 1138823)) (node (lf 123708011454621) (lf 7822239228152575868956) (lf 123708011454621) (lf 123708011454621)) (node (lf 14295867589) (lf 7527136375461634375738) (lf 14295867589) (lf 14295867589)) (node (lf 66527500738601) (lf 8191264170624869285896) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7527046280383705464964) (lf 954848891969896476) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068532865974057410602) (lf 1026915279751708712) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 6375989319) (lf 117660629778496) (lf 6375989319) (lf 6375989319)) (node (lf 16175194289) (lf 7305604288900155785236) (lf 16175194289) (lf 16175194289))) (node (node (lf 1220741) (lf 12214919222) (lf 1220741) (lf 1220741)) (node (lf 12282388643) (lf 1080989262411497512) (lf 12282388643) (lf 12282388643)) (node (lf 15101272279) (lf 8855473099850629562452) (lf 15101272279) (lf 15101272279)) (node (lf 17181802716) (lf 8781532967083465801750) (lf 17181802716) (lf 17181802716))) (node (node (lf 1286173) (lf 1117015861950873696) (lf 1286173) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 8855446056262632734764) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101304993) (lf 765696606900404250) (lf 15101304993) (lf 15101304993)) (node (lf 3309863) (lf 972878685722574886) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (node (lf 15369347235) (lf 8486367050803601473564) (lf 15369347235) (lf 15369347235)) (node (lf 15503777987) (lf 7896161328929044070458) (lf 15503777987) (lf 15503777987)) (node (lf 59930564976683) (lf 5903633720499123699724) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1302663) (lf 102258474024971) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 12214255656) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 131954281152576) (lf 1745107) (lf 1745107)) (node (lf 811059) (lf 6125012669280108625942) (lf 811059) (lf 811059))) (node (node (lf 12282224791) (lf 12482723851) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669463) (lf 8264961094718503436332) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967087259) (lf 125358687682646) (lf 14967087259) (lf 14967087259)) (node (lf 3482023) (lf 6494001596149522546714) (lf 3482023) (lf 3482023))) (node (node (lf 86322065875085) (lf 1117019160485757030) (lf 86322065875085) (lf 86322065875085)) (node (lf 860289795624386718) (lf 7084387493895012302902) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 57731139264581) (lf 6124985639985762959368) (lf 57731139264581) (lf 57731139264581)) (node (lf 3178801) (lf 999900283755282474) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 954848890023739420) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15637979273) (lf 9150593969139103825978) (lf 15637979273) (lf 15637979273)) (node (lf 16175177957) (lf 7305631306099873546252) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187977) (lf 136348770959400) (lf 1187977) (lf 1187977)) (node (lf 16040452267) (lf 1116998268757737512) (lf 16040452267) (lf 16040452267)) (node (lf 990910679573217476) (lf 9150593979034708475980) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986798647) (lf 7010510428015306260502) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458901) (lf 1080976069815566412) (lf 12416458901) (lf 12416458901)) (node (lf 12953526455) (lf 7896071249239915102252) (lf 12953526455) (lf 12953526455)) (node (lf 1843421) (lf 1080987063388291168) (lf 1843421) (lf 1843421)) (node (lf 3211535) (lf 8560262112390119358490) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 16643981323) (lf 4228112411) (lf 4228112411)) (node (lf 141300197630113) (lf 8412634131997808754742) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029808136231) (lf 7453178234893030866952) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408193) (lf 8560181059691454447664) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1269899) (lf 3391869) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 1026906484061798428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551661581) (lf 9150503900445091135552) (lf 59928551661581) (lf 59928551661581)) (node (lf 16108085478) (lf 855785093665898508) (lf 16108085478) (lf 16108085478))) (node (node (lf 12013756563) (lf 11543863340) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 1117009263874179112) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804653068439) (lf 136353133035596) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153058410315186360) (lf 855785094336987158) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 32437673631771) (lf 1080980468130512980) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466155454618) (lf 112161729380396) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321431) (lf 15435907174) (lf 15101321431) (lf 15101321431)) (node (lf 3162395) (lf 8560181050895361425440) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293661) (lf 6715389547731715719196) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 117659958689846) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 7453250292487068925960) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162443) (lf 999907981276201030) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p33953 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45d62c29173898a15323ecc8250fb145c638d83e2900f1f6c403477f90f21dfa8b7c07f03ea45628b6c1eb018945ae116824aa28b050428347778882141a3b1c2df0d0d02c63b180b08e771cec048476f90aa1dba3b0c0530162014c3b088690eee45140975169878608028b3c66f166545963f98746a22f445c103514787e2451a86cd0d9016142c616390b0a2c703948af51618fea200643d8800a2bf020416980c48ebb014c034c0b10eba21e43a38069000a2192181c3030189437605890dd02611fde058875d0ec221e443487470fee019c0038432a2bb017c16a80c4a2b70b648ac43a387820e8a8acc0e50189455e19790bea2ab0cbc87a5153818e03128a8c4a90189453e2dd824aa29b00d4048514381a212648a1514b81a2127c2ee91428ecf1d9c058514980a604c28a3c64108e14516196825ca28709b439ac0530e6945061b78c30a27f0bbc1788ae0a16b1d740584865a16a094a3cfc88110ca1b023adc75b0f3d01b6029806c8f831d2c3e0513d819e099c16090bea2770d6c1a8513980a600e4033513787860bea855c0c3017e42aa873c5eb0d0d42fe02990e7104a1e7c128800f000a42fa873c0530e9e1dec87350d9a1b2095289ac6a9061544ce354830ea263437c3c150cd802a02c486687328f6320943d850cf8102433a897c2d90d0d1fbe43487ee8d331a6482647fd8fb61ff239dc73b01611d7e3af80b0a25b44441e6512ba1ee0802894c0530192023403391278e961d5a892c0ed025d09fe1b7827ea20f017c883512385ae0eea890c07904fd447e138911d8f4e21ca88dc38b05da0f323e8c8810fa1446602980cf03ae08040979117a1be1e4a88ac7b10eb720943ad511381b20acc18350db80fa036415990daa22321bc3f0510f85aa0972886c6f322171c5c436888110fd1e9e43087a6a21305340a483e48e831d0440b510785aa42aa882d0670b1d440e17a83c68fbb437c3d647cf8f9e222c3ee486f90e221ba3b2c76501614406082832a9023220440850ff82360caa3a2c3c70e8a1f3a87ec1f3077d43ee30890408ed71dac43d87488f5321e43d450f98456177c12b479b90d21e6a87bc7930e9721a43a550f580aa02c486e8136a1d7222c3e7475590f61d52821c6c10e2e410c43150db8092026a3d5c87b0f55436686d879a8f2f015c875475383aa068c058808f0e771d7443c87528e731ff4058873b0ecd1cc63cb879f0e621ce43a387fb21b143ce3b080b08e6b02c43ae87610e621cd43a387f721b3436403450f1816210d43b090ef90d21fda876c79f104a1fea875c22b04a543a61f884f10875439e0328003025d439607180c4a1c7020c06250e185c2017c19c90aa8e6f1cdc05850df90d21dda86ec77721b721a43b047378e6e1d8a3e2c7390f89436600384348ee721e43b950d780ca42be05890af0e8d1e1642a87848ef31fcc3c747378e6e1de409750bba1761e5a86ac1dd025d434e0ae832aa1a321e43cb478190f61e02867c22f05211fce43c87f2a19b21ec3af50cb8f1e080a864c0d3218f080405890af0f1d43161df82d707d1430e05b8306a1831de442a879ca17f04bc03290bd8ee642ee43c8746a17321ec3b550b78e721e7a423c881108d42d63cf80b10e721d92859c7570e6a1db408350b1845609423dfc2f701621efc857c8790eb942b602f82e1215708b412e50a986ba1bfa42fc05f05c208b412f473f8d1e0ee639f885e876f0ee406183b68f9b1bb41af8143063e0d423a1c41f0ada137a11cc7430f9908de11b82390d9d1d063a088748fbb1f741e450a782860d4a852c11b02e541d683a87ce8e7b21bc39e87e1078d428e0fe83e8a1430c5419550878e2e1644843887ea13f1b9c1ae8700a13b1b9c39283610e0141ce3909072a1371c541e450998286141a84bc23300651d163a287dca12b0bd45d35093845e012412550918236422a847c3c906661f743e3c88b0f8d42360fd83bca1170c5c844c3690655421e4408826a10b12f428e856f023a1382840c3652101420e18b908182460caa37ac6d10de941fe2b1871ea0fb1b94294872520f70d9c380481390e2204a83cc0e307d141de026824aa0eb222c43550738c5a1bf2838c6390df90c1618282ff018941be11d82df051541b616e8288a0d70b6c14550698b1a419e4378871105141962ea871d09bd08c6118822f0705418e1bf8383010208bc16e828aa0c313f427b810299e34184307861b19e1418667d861119dd417e39187048fab21e43ea505d8ff2416e42a87788bdb17942f686cea0b31b4c2e590578e2e20d44388882846708c411986ce8a0b1b0c3648504a0ab1c9438250538dc61c0a828c0b5017e089a827c0c3044d413607083d9061d412e088823d0065142616c86848a07142436285028b3f168c2cf871e8b37166c2ca871ea0931c5c1e3887f11021f7a823c249048200ca822c5710e3d410e445887ca0831b4437985c7207f21b4419c881106540f614f903b8e2e1ee44308884a07319a481bc5690e3d40d625880c4a0671c8c1b190318a6e1c0269bc6c90d8a181c30082e304b934166828d0f0a1e34da682c5110a263412817c6d10dba1bd2816c38d071e2da2815ca430716284a814c4c1098600ca813c6511659409632b82f10d25408e384831307260e141b8502185e2195c14f501f849e09c2378c6d10de1) (ReplayFast.packedGroup 6 0x48d62b18099246706540e752318dda0d42917c423245b12f4271522b8846139a914c8671096191a913c4bd09c14896376814306a1488e395821f07c948862b2921ca43f1e2c441521d832a1522832c42320c9486e40984d6a4331ca438f5217904e20a4408921590de135c35a86f4a427195424152118b6a16cc01952018aae4802907c84510f9483628984d7020a0744888c1fd0b250c0e17e8302843b44441e4420f843a083c062520b85e20a8a904d10b0de1481e18b837ca40b08bc145520380f601d424151f980f601e48fc520180ee01d48ffc38d036b07fc0da51fd90de1bd28fdc4b5018947e62d58646a3ef1cac38f50fd85ba0dec87e51f580ae1fec87790b721e6002c12951f380f6127441651f18ac615328cac201232a02327aec04b01393b0e76181dd23e13b0e7618ec103ca3d72761c1e303be079c76151ab81c646aa8f8c1e103be3c4a8f7c43522ca01928f6c1ef21c947ae0d4808c873f0b0c1e1839ea3d300e4068826d00c9479e16183c30eca1f641cf51e5819a11e401e80908e77033423c803d0e75478e2b581d0a3c300e421a91dfa2ca019a8eec0410139476e0f880f9033947663348496a3af02e434151d5811a465410151d381fe0c5c0ce51d1a0aa417c1134dc3878607646e145d183c60cbc097445d8ba210b422e856109c1473e262855f0afe151a8e6c0f303d206ec0ce51cb84960c6419550d98eaa1eac86c51c983f616122fcc71d0b4917ce2f985f90d9d471e03e81ce87ff0ffc1fe86cea38b42ec12951c3865e44948608250892b071c24a91c187be1c7a24ac1c70e3e167c3558311013212da15bc2b7092946fe0f680c487b70f6c38f51bd879e0b5c89951bb86161ca41f2513381ca44ca8dcc1a3040146de02e81f7018946d603391b3a24e023a353c6a70e3d46c616b80c4a35f0b64183516d80ba45b2351c6ab0d461c7a8d6c69f061d46ae2ce8226a3530dbc164877f0f5246a40078282a3530dbc0ef8182a34f0eec1de91a5863a0e0a8d1c3ab0189466e16b919aa3431984822519f83f644aa3a1c51b097a1d0a8cec3ed0865466e0fd9158a33303c40a3519783ee017489551958eaa1e428c9c013086546463b68756a31f03ac083518d8262430412b46a58d4a1a8438f518b85721c7a8c4d0eb10f945fe119824aa29b13c409b50cb905a432a8a5c4d3021145261728684a28f04c4898818487e70fcc2225143862e0e0a89ec4e90bae111289bc3ed086944a604e917f044d125624a809ea1f30b941dd50e9a0ae172286cc08d000a0a02859d0b3011942d63a5806ca097036c248809e87f31c5c3f383c887ef0fe41fb86cea05b0b941de4db98e421c121aac3291b710d361a686c706a940ae87684348ec3017c3b0473b80ea1cea432c05710c9408602b90d88ea7032c3a9488b80f6450a444c2c122951cc602c8730910f047c825427f80f209fa442c2c3226d220603d914690ff016487c487b893643a243cc075225121c6030915890d3075c8a4486183ae44f242cc07522990196029806480d7014c035406780a6019a323c7070c8d191638386448c871c1c32145c98da617220c1c0770305094602b8250812301d4048428180f20a020c2c0770309062603b8188886f016421b443580b210d2046c075011911be03d846e88670164219443b80b210ea21cc0590871061e03b818684af015c12b425380ae094a12ac05704a904de02a813682630154098413380aa04ca09ac055026904be02a812e88db01ec236408f80ea023a26dc6d509b5136636a84d889af1b5426b428380f20a0a238c07b08e11bce36886f286e31c241b843778e120dda1bac70906e90dce38483728def1b4437b44d58daa135242bd02d205521561c590208b971b4c2e545c58da617122e3c6d30b8d1f2e43887ca8f4b21c43d2483590e220d2427c88110fd202e440880a8f6b22043da478991021e2240dc86910351db6434876c905b21e485a472f90f21cba3ffc879109d1fa643c87fe8fcf1fa43f347d38fd21f4a3dec7e90f791e363f4878c905720b44154817905a205a407c82d101d1e2e416878a90972184425483f90c220fa406c861101920de43088368e67222c39948459116211241ec88b10791f6e3ed885890871f6c421481f8fb6207a3f8c7db0fe12096412885690832094420482390aa208a40ec85510391e5642a8794802b21ec00a47ed90f61fb238bc8890e2d220e443871690ff21fc38b487d90fa1c5a433c8850e2d218e44187168d83219c360473390c61b0200ac73300291cbe39780149b87033c0298dc2a30f0dbc0ef82c9073d42c602b90b0a30b03b486ac05521a9460e0ea9182a21f017c887506f810241ba835c08120d541b6040906ca0e31c8483840a380fa028a04fc07d013d097602f825c88eb020c23a426580be0992130c05f04c1097e02f825e84c7017c131429181020a42144c08105110a2e040828a851b0204146428f81020a3a0a3c05d028d027603e809c813701f404d40a180fa02820cec07f033941ce3719072a2570b940624dc3a25601926dccdc3034e36e28c1c07701d606840c151818e5a1c7a3dcc8610f7145fe24a859ea2fb149437286fca2f70b0c06983c305ed45e605c8684a24b077c02b832f22493d963bd87d907493abe0d181a71eca057c757444580c211128bbd0df0fad)) (q (ReplayFast.packedGroup 6 0x8941f246c18d823a8640b84d49caf1564920495d8cbe1c7a1cdc39b116e1cce03e807f25e10e7632e8e56873725741cd88e712110e6e0a6836511fe2574368855707360c4c36e88e7070e1c2432d87170f7a21f4041807f12f609e42d5889b0e660e4425c91f10a9a255c8b8808b05d20a8a1cdc6dd0aae161c1c386d10e12020c03e8073010201fc7508883109e20ac43686f50a224bbc189855704f2226c7a88ee51ce63eec1ce839b010e068c95f849b0b214bbe47392ee9d43020c03e86490cba194472b89b912f615b4214849692bb23fc289855712460e1c3688709205e21b442786490ca2240c394895d0e3d3a6e7508e9b034638b297bd2170b1d23ce32788f2a5e714ac26f52ed8dba4102975c07d01020c0472e52e78e3a0aea96bc07d00fe15bc09481ce9d4701f403f8ea2a5ab1ba43bb52cb8cf620943b241b78e2e1e340db495d8aa20e1c38486d1122a1b742b0855f0ac64bbc4ae865d248347f44314eb380fa020473881a71d65485605d808300fe4bb4907c5850a9546262d585c6a21318843794ea38ad6087c0e64e998aa61b44289888310c6205c90a4e578ca22572473c08300fe15842b4c4bf0a9905364738e990ad24bac01380bb028e02f41da8e57029a0da44584e5793c214a496f871b25d905360a9814d1cad3a664a0920f11cf15a401380bb028e3a64473852913c13a6639289e091cf02ec01381470ad2239a73bc86707721a326cfc709010201fc1ba8d9f2311397633182ba8e7f1cfc43348e7a48227822b4ce5d12824bac7518569116e0e4488488e71cee23fc74c8f3384f2274274cc08100fe3a6273bc0bb004e051c041807f1ced3a6674c81531ea13a6603e808100fe394479981a91d3144264a0920f0ad1212e42586449cbb15a4751894122123974907d2fb124524161c98904a21301f4751871d01020aec04180bb004e051c8e78563258139de8848e77098a13cc2a751098106473c2b092f9134d3d5615d80bd01660c3a73fc279241e19122b4d2eb0ad222da72ec71d00fa020418082ba91371c241c392ca8ad315a475180bb017a0efc44d49ab90ce0ee434849039206272432b88f29207192c32888f69137226c473c71b2211226e72b815300fa01fc73f48978c3e186c46e47cb8e124b2a3e4c7c90ca619344e447c99356192c4d745699d464bac4a080bd01760ed43e4889712060e242a886d10e1201f403f8569109e1f7c1e481fd1cae053496a8f548ad31c7403e808125e6239c15d82e9078e1f844378245122222f432c861f120a1bdc2b4856d25cd1f2675185510e3a1b4497589410e1204b403e808106261b7472e889b070a0ccc3e487cb0fa2213c3f09023078e0ba414c82bb1125397605d80bd076a4bac01381470166020c03e91cf044e395c0a692d500fe3d5272bc07d00fe397472b4eb58dba4bda751c0bb004e4bb40a34e7780fa02041b78e77034e3ad272ed2d71d46069c72e52fb8726254a72bce571e6d4be62898988a5ef0ccc37a823910ed4bd640b8875205d4bce3288914a5db020c03f9172a24f00d442cc067224e2162975c07d00fe4bb4974871b25d54bc610b92e2a5df25ec289899aa5db01f403f871d25d707340a481cea5d3159438f52e79212144c48752e580fa01fc2b5821903994b8e08d81c8a5c31d0426b52df8dca1c0296ec3b910cd486e90d8862a48b491426a52db8da21bc443692d99066213c35c85c69d3b1b9429487250e01395e74e81a91cad4b5e0d081a31c5d39fe7aa8e7f034e3ae296ace7f03463dca969c2db046a097a968c0e1259e08b488786eb05aa0c1c1e98315065605241a852cf85aa4b1a966c04b013d4b2e328827910fa43ac1b8423b8d9e08ec1c152c980f20afc3b252c7845a097a962c585258702dc25b447189320fc421d916108e116662cc8584a583039425b52bf81da437292dc4750ac6496a95ec07b093620b27a2cf4908f23d1295dc2cd03ce43ca95cc0d90556027a95bc1f306f6067295ac0e1237d4ace35483d906114ac60f780c4a55f0b4c957514f8526453a957c2a905194ab63299268a55716ac82052a98b964a9e81f86f2a54b0e2c1e4529780ba4a5a90ec4c524394a8e2d585c8a5434a34062807f07054a7e368902f0716442a94ec38b05e2412294dc68f25330ee443951dfa3be10ca94bc0610a05445614b808d222a448294ac64108dd4a4e3c28759011d4a460ee80ed03054a3e4158882a29700fc8a5528d81020b74062528b8aca073a944c4d30a291dae269876b00cd4a1e07480ed1c451dae3b58108a1bb015486e5285852e08ac890528380a200ca940c5b724ff1bac367527d8942176421a527b83e203e40a3527983e60dec16e83b4a4ef0dec836527585aa0c2a188c0d9013d0c2618880b9061149ce1d3831d06f949c62b8809903a149be16b83bea4db466c1f4526b8a6e417a934c5a90b8d499e25d850d09ad499629b856b0b49498e1b490fea4c31c9438f525f8ace137a319c6e70c66497639086fea4b713142a4525981e6067292bc6c7211149563c48826a4a70b741de5251897e137a927c0db096d493641a8848a4971c8438f524990ce0ee4349524781b6027a922c8171105490e391871ea4831b9483d523f8ac212fc27051f98c9a47e291ec195228548ee40888330b8a1af426a5239897e139291bc6350ba9) (ReplayFast.packedGroup 6 0x1b341a953a7a17a019a9d2c31706fd4e8e1f68436a33346640bd53a181b602828f7c2df0d011cc68f78730a61308ac984539fa00a40443208fc0a5471024951539da73a4e7c32a865319c94e7e9ce8d710cb233d29cec64b0c9e1934673539b970e195c69253998ace13829cbc6eb0b6218029cac05b01aa44aa8eec0d523b94e4e5028a0d0812281a9c8c22f04954e3e2dc8032a71b154c28992daa7170e0c1df506b846a41aa9c4c72726910d2e302860106961ba40a3538783ee0ef29c2c2d504bd44c68988188a70701dc07681dd2199262e32c85c492df262c4b7851112d9262e289850f13154e0632c9040a62b177c98a537f8ae207429bec56d09c94dee0de809c821704c43ba90b902154a3e9478592a6f3165c2c2537783ae034c86e5375865a49e28cac0cb23294dce1e783bca6e3417421d536f90a219ea9b6d0df02614dae02e8176a6d307949b3c4f102614d96178838b07994d8e2cb8172a6c306a49b0401580f208ac00a53618196023a9afc6ed06ad4d7623c808e821300ec0658108a6b701740b9535980c2017c3748606a6af0cb409a5355865e2182353c8730ded0f6e1ed86a7268d4d4e13c9022a6a31b6c37a534f83fe164a9a6c4f104ce232a9a5c22b10c91e5e16387969287250c178897ca693198c38f5347818202d418753458ff243bc82d90f3001204c29a1c5ab0c9a171a9a0c6c90d86141a3a9c0770ea54cfe4008798a67b16a42e24609859a455a302c6090d86181279cc03521ad397e1338fcc821306a40844e599cb23ce40d38e5e9cb306a40d08e58a67713a42c2533987e211b295fc1dd257d46462b0871e8213023c8c88108a3df004c00291eea66f07f40b853358cbe1752999c03900ce4cc620787ed0e914cbe32d85ca9e0f0c041f449299e0e231a1b0c6e706c224a2996c6670e3d4cae25d84d4a6531b9c1ae931ca64f0bd41e651e187da47823e0c7c105f1401e05f806100ba4c942c24f0792ea093c483498d8d0618224a2c3690a724c9c02e80610a06017c8038fff1e0e3e8427789450dc61b9c4c6890b049e232a4a2d00700c23ffc02e8f0709de140c06087010e0641c43928991128a44cc46582f51fa94c9e05f806100ba16143729325898a141a991c05b1c1d4c867ff85df201d4c7e2b281950395378e6f182691bc946b606080b523593d86135826d1ec13ade15483069b833adc6e0826b1d514c7602f805d062a0d4a98dc5b10c0d0e7e0ec839ea6330b0443247318e62094a847c1dd03be423a98bc31d06fd4c5616782529ed33dc41338f68a62702e43435115846e09720c1c36f052e4c4c0c18003001e4452989c7870f0a1ec43ac827f000a0232988c09b208a027a88ac2bf22294c3e0ee80ed026d4c36263930b88061b3a984c2c704ad4c1e0f18136a60b077407681a1228d4c0e2018474a5ff017c12f802901894bf636c86f0a5f71bb43674faf8b5617127d6c35b21413eae0f6928c9e970e3c7a54f6d8b624bea7a5c65d0116219c40684849d7f19bc2d78642931f19a404c82ba926b105c2138032922b196c1c582ed054d244e296923e9203012c05146fb91ca0e6c49892fd0df6244c4808911255a0e6c498893525fa1bec48089110ca6244c48a87251066216c1b280bd01760efc1f182e90d1d2406122839a8df7271c1278365126a3db41cd92eb017a1a041b28901126224d497e802904ba053405d802b01021b9422283bf1e961bec4c789d11d7e19bc7c7498f9dbe3ebc7d38fab0cde13bc4c74ebf80fe0dbc7cf89991d7e13bc7a34f4b810201fc7c68f4b06de3eb297ed2eb13b124d61cd92eb126a091431d4f519f0e3e743208fa4926b24c405e802904ba0e6c97583651ea2246446e893513793d46498839b25d60d947a888d7017a2364340866f20213d46498839b25d60d9405e808301023d447e090050d0226ec32090109ea324c405e839b25d60d9434080bd0052097449a891520213a7641a885c922b19bc48a4935849e3e8a499c9c10c2e237a498c9310c1a0e6c9758365126a23744de86191266274a49ac931126a188430a88d6926b24c4472860d06ca185c4e089338a724152498c39b25d624c437189d913c2188447249318c1a0e6c9758365125224c44e988dd0c3e09144d74931873624c430d8621048a234a498c3650c1a24a41cd88df125f187412289b0925b1b8c494c7250dfd24061cd92eb12724bf4480836525fe041409189291182091449889350c3a24ec3928f511d3a24bc4969267102a20dc95689330dc618c437f4935848a24d449852ff87360d9419586c7048a23041cd92eb127224c44808365126a3db449d49358c3a194c36e90410b5624d297ed2ff125e3a8c44c855b25f947168e28064a6033bbc7c8832f1f954bfe2a992fd91ce24a27ddcfc11d0a0a5c7eb439b873625027a8c3650e4a3d421cdcfbb07360d94395855f010601fc2a686c520614bee31585d49f773eec1cdc39b13c14be608284d69f773eec1b28e9d13314bc637186fea5df0fc48665171805209727ddc36509d2367c7b6c7250a721c026cfc0bb010601fc36285850a9d148629092de8737248c473839a933708940ba4733844a0fa21cdc8ff07360d9439988b71336262413c865106260e1c03e80810ab6367c4d38e73034608947b6499b8736266c39583651ea302f405d83bf1dcb))) (q (q (ReplayFast.packedGroup 6 0x41c6372852520e153d62928702a8e351c432586510c9a2e9aa79c11d0a621382a78c661249553be2d58644847708eca3350578e0e415c7d754ed854a1ef441d54dfa9be1a4a425c8670b56212aa75c2f5176553a62d786df0cde178612785e099cb018406244db820a136a661ccc319c9539e1ff8444a8371b4ca0d54e5a816172aa71c2e3222953860ca831720c5537e1dc87e2a9bb0e4490354db85da1c5c82487bd29b30e44a67829ea9af131c82354d58c420bd49d654d385e20bbc56854d18722533e13b9206a99b131c21e8404a9970e2c42754c986ca43fa347c2ef0d1d531e26386cea98b188417793ac8e7f0bc439f54c386ba42821b5c53906d64152a60c3630e05494e1c1925306fd52fe178868ea97b156466e54bb8cde3572a5cc22d0c0d52de33f8fd8a96b1c1c6c554b38e0e213aa58c5b1295151ee0be947aa46f197c91b54af85c60972a56c22f291552ae1af9224a9531104a0f54038db6500a834d0690de9529ea53865d0c9e2e1aa53ccc70ca22dbaa52c1cb039e035c04f535f82864d7a93fc5b124fd528ea51864f0ca22dcaa51ccdb0cba2e7297ec81725f94e6e9cd864b0ca22e22a50c6dd0db22fb2a4fc2ef053d527617683c6a92301fc00f9490a7db154c9f6549b86460df2a4cc6dd0db23052a4bc6d12481525638c85d4a92702d425b40d981b20c2aa48c37f07020204191548f80fe02041c0432386460c9401951c780fe471aa46c21503a203540b94bd18dba1b6c5e8548b85a60a2a837c37d20de1b3aa44c3f508e933d667a864f290f19445bf4cf5976e197467c4b7b99ea19443258bba96f32de432786510c962deaa42c6510c962d0aa41c56f023a48e2a40c3a706be4edaa3fc64b0ca22e7aa02c665280951f61718682a8f707f40e554798a72414aa3bc84f0fbe0f32241c08b0905100e20185d499eb362432b8bb696f32de467a865d176551d62ab855514a12de632a865716f151c6a3886570ca62e92a39c6dd183151c66b8865b176551be023809aa7b7155c9ed546d94fe196c50852558aae4952a35c6eb0b721b3aa34d06b06f9519e1c1837f05ba0a2a904c6d12411441688286f4a8cb101c27254638c3e27f2a30d03f0de1517e32f85b10c4e1752a2ec6e90d9d516e32686511419516618e83b106f9514e29784e0949f514c2aa8557149d515ea2b8c770aba28eaa2bc5550aae28d2a2ac55d13e1514e66c855d14e55146a288ce10aba29f2a28c5550aae2952a27c561097e014402684e4a89b0bb48244cc58c9e1934662473d8e7a1bca953c64d254e3ebaa25c65b109d51267d78ea19d4220e2a23c8250ff5410e363825d0c1516fe2df9042a88b20d43f05443881248ea986c6ed2619510639086390e0950fe2898c00a87b1b94367543b8c7250e629c8704a843508441c54378c0a16e488754358ab2219aa19c553144120f641e886aa1f716a436c90faa86307fc1e6542f863a1bac1a952458daa4912a16c62d0dfd140637484410a014a8e9518862a77f15949df530b88024c2a698c50f0a2634c2661c64d19854a8e41a92a2a8570c741d3837e99cb339432d865916f133965d2865d19c9330e328864f16e92926a158cc31492155452c4cc38aae1574661542b8ab2154c2ad8a4ca853012404e542798ea157451b43cb83fe0fe20dac78d0fce07fc1c6838306fa05f41c881b50796021417482baa84b193c3268ce8a847036c04e5421902e136aa0fc6e90c0150761fd847494cf143c533541b8e0e16ac3269419a0ae171a833c58f20ce1bc2a0bc39327c9475636d91d4a7ff194c9ff54158a26483437b541382fa0732896d12d0de9504630f8b2ea81f082c062520d8ae221b443a881110564832a06c6e90a01502e40b8838a813132401954078c322bf2a02c4211ed9500e2879240a80320ac2c953ff8c364ff6427886d0ded4fee423885b0d194fe612e8604a7ef1b942928500a7eb039418753f387660d429f8c033064a4fbe26486cea7db144c26d53eba33205e2955c64d25554fa62c990670ded4f9e3378d22a7cb087481753e383d20312914c70724514a3e0ff928ea7c30d7c1a653df8c9635da9eec86d0de14f4636993d0a7b707fc0d953d985be1ab292ac1ff0b2649540d953d588c24f529ebc23505b60a429eac44d0c094f4e0f48226a7a31c1c32685ab2451361e6c386531ae54f3e16f8682a3ab144492041838586060a7a5c55d1e951176028845c9ed3032c8ea4f619ec23da295dc05725754f360678202a3870b348e152a38c9a4a8a9cac07d2729005602b8014a79707840c452658432499295ac2d7256916660f78598a26b039489a51eb807647aa901c655240509fe164827e910b034c44248818932220243fc2cb10fd21ee02c887a90f300d443c52f38ace4bca9b0c03b26c11a6616c8698a7931ca47834d9f8dca367a75fc64b1d7d49d606e9274a55b183c956502d83f640b2933c55324cd48762b2921ca35707bc8d542b781b60ada290c7230a4123ce32e88f2a78f046c7d653c58e1225029e1c01d08e94f062ef8730a77f06542a486cd07054ef616f80c4a77708b412e53b9a0760a8a9dbc31d069d4ed628d84dea4bf14ac25f925ea767149c28151df8c26196c93447f78fee000400691dea76308b413052fd90ea4bf29d7c6cb0c0d4eb634992990ded4eae0688730a753) (ReplayFast.packedGroup 6 0xd4046562f86ca05e2b16c0ed026158ae30f89f8ac5303b40c255cb83ae572a2f3c5e70d9d3b060ec8ec0ac4f13bc28a562587e2126421a5623806a019ab10c0fd028d0dce1898372ac3f07d40ce561d80f201dc728511783ae445c097561b857e0beab0cc6670ba9585e11a82db04b9585616a830eac270fec2225611a2d6583e18a8359009a0caab06d1f5086a511e006801310c919dea238676ac17128c2c65609a346481c8af83e2ac0f050c0bc5605847221dc9a854f58dca53d2b01d55500660444195543986d21c84a1c525d86ba4972acec35b062a567491852db8c36194c36992db0d661ac4a0c5601824614bc27155ff82524282afec5652495208608d948c8aef15dc0c28781104157ee1c8824d069d57e61ac90a0a7f70e2442743e78e520f9a321d3fb0c8557de028957ea4630d6c918524f891a493a425c6d3109554f60318e032a7957d62ef85db20014eae16093aaabe7195457555f19ae6196467b55ef850a5382af6c1e900fe4392af5c05321ad569e01b80eb0342033c0c295a700cd57a60f284ed2af9579e24f919cabcb037c02d81fb0189578e04082db0189578624c83f1086546d623c91b4a79b16240ed93cc8ed700dc3b555df83ba04c21ebc3d70e3d45360f2914cabbb0fb4269840cabb73e7c1978feeabb3034403255d78e9a019aaeac7f920b604c2ae9c6ed132d57467fa85df1fd54f8602f805d27c1573e2aa858ca8a715bc08e9452ab9b14bc91f55cb819e080487bd0f700cd57262119236a20b154c2899104a5334a6437955c780c2017c7cd84f11f4157166f885df1c11570e3249268a5c34b84378433186260e4c19855c18cc61ca418086acab7f1bac98e55bd8cbe56ee2118f6c933f13a44b789810a1a267a9edc38d27b5064e2b28192a3b302648ec55218aca5482a79c56f29e553be32694ee9f5f19347d7539583f64e52932c72324c947ae06591eaa407155490152518ac24942819c6e7206544a606d91288e6f015439b508f83aa423a8f3c1d923cd125606d8494a68b01549a2502b8bbe40ac98a55b983ae55f2adbc79d0e9a01940028252a57f01dc95f55b5808a425aa25c6d328954b6636992d8a73314b49cc421d843a1bcaad9c1ff0aae163aad8c07d0106125aaacd5512ab1567e1c983c6a9231b143638102a34f01fc04080bb017a469ca48410f864600cc08781910992567a06ac0d5013d56be2d9841d0ba956b60e4927b02e156ae3768506ab531b2c3618350ab4f1e043a445fb8bf61b3aad2c6eb0c0d568e32791d58aaa4752ad0c67d052155beab78cc0ab3f04f408150d9a1b21d7aa63c6ed298d567611690a6a5030c54940559b84f20a7aaccc11d1225565e384870718dd565620e84c109c9564e32e865118754fbe32e865118f5344637493ee99bf01fc04083829997337c68885551995337e2a9855919bd56462d98474aa8b5514689855919c155fe041957eab1f07ec1bf558d832204540e7520f8aa62c028b9d173241d562e2a98592ab1302cc05e8306832704540c981cea5f7131497d428985a60a2213ac2ed04e9430e06190c2ab0f0e2cac2c38516b1560e117828eab030c5c195503d84f240f2abfc3f5006555f60748130aaf70b7414854d78c820a027f1cfe32ab2535aa4ec38b293955e67068fd304ce3e7aabbc11b02ed48c60a190a7246255d6170825eaae70b94343555baab62ef2ab8c4f1257d55be639839318394ff636893fc9fc70c5497d4f819f0240641e18fe2aadb159426681932ad711d42a6556988ea54d20c7c18f0a91559e1c3838b1861559637595510d9d558e1c98c6eaac31974153555f957e2b341c98ae0aabb0d4c07e86ceaab7362c13c8c72aab31bb49f75557822a00caaaac319063600ca920c6d129324902aa8c31f2aa1412e025904aaaa707e40bc5551864200caaa7cefb09e23f7aaa6c2e304bd552e2aa8592aa93186459755478c9e31daaa2c5530aaa33329f2c393070a4f92aa1c18f0416072aaa0c9850a1a265aa9fce112a7b3f5c1338fa28317062c0e450a78dda429aa9dc143069954e67f78fd307863dda3fbc0590fed071e0e3871ea4870e141ba40f78ad6490a07ac0f501ee1b3aa9bc1ef0b09503e10a940eaa5b07b41dd4e03aa5a3e441358e02a3b315c48ec55358aca151aa99c9dd11c218644e1553181260732a97c6db0db23512a96c26904da37c272bc6d10a1e395a8d1c3a9234554ae00b802500b60184a94c42d08cd549e245871eaa4b49ec0b955238dba306aa90c1950a99547e36284deaa3b02e405b83bca54719342ac92a2aa371c1c69455198c3e2b729ffc6d327fd48762bf921caa2f144c68d4d018a2234028eac6d123a95456394830507d1544e37486cf271f16dc9c755118a1e34e2a87d46b006554360ca837eaa1741ac30255098c3e2c62a83c41909c91a9e35385c6970314442898b80aa0b065490e858324a546263269188a5db19342d5861f25d9540e30f8b0ca44f146c91355018c3e2aa2a7fc3bd05ca0b8430254fd8f6a1f7aa7dc4c70b6e5172a7cc65b0c9a2ed239ec61b05e21cf2353c8370d4d53de2d592eca07f40fc37b52a38da61c1c95151898de240fe81f9188a8d320cc8c453b7863a51a49db537f86ba18c48294097824a025c9bf54bba9763592a33c32528cd53c62b894f0a85b1c84373835d2859)) (q (ReplayFast.packedGroup 6 0x5fe0bf818121991376029808300fa01cc040807f1f3a399c7a08f9b1f0e032401a817f030212641f8827b04fa4332043c0bd010200a4043880509ba097c4ec869d1006272c4e0893b048a23e413c86871351276626e8805010e183449986e713b21c8c85449d98c1a1b9c4ec89bb0e3642a24ddc6651375276605984b6938f3ccc4a049bb884256c24d4c9a90bb617647c549a99f8a17747c748dd8dce497234ec08100fe46922bec4af044d13764028087017a02cc30693970afa237404388050c1a4e5c2be82e9017a02cc03f865f28be1a7420389a9060e0d84a158359062a272c47c893b06561944acd81050f6e1c7c93f88130aa2137425c84d9130515f64dd857d048a02043198dd51396237c49d88f904f237e4176894d06b237ea4ddc0bd0d06116ca2f498da5a20f9246ec24506152016043860d100a26344dd8029291e443c46e49bb817a02ec00f80b313760e6c9759171137b1a0c30249bb848a56224c6c805131a26a61228086926724cc4e9498d817a02cc1838dd50df5254e72c8d80900b20144a98dd5017a02ec37d83b492a7201405e80290c1a097446ec0bd0176020403f853b2715235e6ea893a917b155c9474805810e201445e892311ae091447f48d78726274404082791f6a0bb447248bda91e2502402c95300fa0204a47839b0cce0aea1aacf950bba3f82043c08706aa278229dc6c7275d0d563069439017a02ec00f80b322e2201430683550a7521ee041807f0d8a367c2af854c900b1b8c29d40878c1a021c37ec6e70a72530229dc8dd138d021e04389b1003200a446f86130c3a27044e986eb0a761bf44a692eb04951bf605e80bb07820eee6ea83ba8a773eb41ad831502960d42043c53b010e1bf44d489c1100626f430e88d690071b9c306925c8dfb14ec30689b90c26183c46f86e724ba276229dc087117a1bf405e8687017a00a413280831bea020429d8df70bb226ea37ec5dd138d14ee6f686411bed0d5605e898c810f021c05e80bb010601fc30683550a9e1b1436486cd0c02181c66f86831c2a0eea1aac0870dfa18341aa88e7017602cc041807f22ea161429d85630dd212dc05e80bb010201fc40186cb2716337c1dd836125d626c44c18965139624ec47c840904f237f2401c0bd0052181cb2486ce8dfb020c03f860d0abe153436286c90c0212bc2bec0bd0d050d5647380bb010600ac00c807f085a47c42b186c50d9213142a586010b0a12bcb1a41878346080a043c8bd00b2020c03e8073010201fc4f08e1d22fa374437e8ec306aa37246d98dcb1bb2375c24f83f1010e22042368ddb08f259dc22b8dd2810f0b241b788051006201c3d887850ece4f2c0c38087001e09fa1aace1d228645f46e885d700fa020403f83551b763784700836f0afa1fd43c09291034e0ca46e2457d8106589470f43558bae020c040807f093e13c42be8ddf1bfe0dbc21c807f0106377c03e87f50f020d54948457d8bae21ec3fc882309e2127c0f1857c9ba3175c041807f1c2e377437e8dd127f2386a8bec08100fe0e040a646fd8dc618348be87230b2e1bf28bec083017601fc30691750b0a1c6c8be53f983ba03b427895d510f5450e37180bd0052183437f87210d064fe270ec6e3017a02cc03e8019010200a4306836106ba1bfc38c8721061e0aec1254e1580324bac8b54df38e320aea0c1c1a303053756040807f2285244647b89c904f224e245ec8bd13c201fc04180bb0c1a1b8c1b49678917b18344e3967d1c3a23744888613017a02ec013802904be37cc8388363028e22f46ea832f1c2a0dac1de49119c3a02f401488d304be37cc127835d12212376b3f86130c1e2372b3fc9af0c2e234ab3ec9b10c26237ab3dc02b0032239c2164e1d80fe020c05d860d1c3a59e637f871b0e4645ca70ec0bd00521b9c34382651c3a176c6f95677817a1a0c8398686aceb19942ea524b8cc6492a515c7070c9e15744274a29acea28ac2a98a28aceb155c2ad8c40ac3f00bc26591f12c3e151ab39c5850dca1cb2a30cc850aae28da7d7d4611f5d59c62ab855314b559be383864b292d59b61c78557109d59ae2048faeacd34bac1cd566781d204cab32c28506f9598e3f98818acc30654a15565fa2ca5782b2ec21f0b49596e3a38064acb34594035565781b612447ae565583c655f282bc64d20ad087636e821caca725bc4ca565199be0532872c67d21c9577633e86ac8dbf00fcaee43578dd60d5a2f0c6df0bc118ce1ae8632ac9f3e8c784832f1fe5593638483852091566e1c3959aa47748ec9ee564b850e0e0ab24c34104b9591e3849208ac8b15b421484deaab35564019558f83ea563ab21c05301a20afc05850998dda426206ac04101a958f602492469adb1b748844b29ac7a2ca46b656418ade13929dac4bd276958fe04082df21c958f60d48d6ca7830b3412a533189424f0294cc03907de11e49988f3581920192752c2df05213a7e36f824f06611d1681183930e89396e2b684e69cab1b542ad884e9b0338cc75281a31d3d35b672d81a11ca92ca60d38f3496372c6c6b68b211662183c5944b27a5321a4a58dcd81164e2c7c30a8b1a964f184430d8b269b03186430f86211ad535b66c08d770c2e35b26c0c6130c3a36028b8d171018958ee1338e6eac730ca41f4563784da01b2b1ac2e50d0558ce13395b6ac63) (q (ReplayFast.packedGroup 6 0x38b24e4c33d1c59271e035826b2776389a19cc3391c5927068c28e22937701e49a549b180f226be9468e289357095481090d10002596a4d4c1691c5926862328e3b0d160b3c25085df1326260c9b7499384d2099c71d898d88ca36c24c1c5df094243bc3cd843500264c524bfc16f1c5925ae24394888fb7126471a80832bc919d62ed82690f2e1e843ed86750c8225ac71a46758d16176c160867492d7074c4bf80e31c4a07540ed896a92ff01842ed8269251a38a43cb90d10e8e50742438e3123d225c62288db092d738e44b0c5431c45255e000800b238925362ce85849297455c710493b894238f48cf9303095a475a49cc0cf02a63892499c1571c5924c62ef83ed094210ea497c2b32095024e04981d0925b196c32c8b7e924b32842898c86923b144c59e491996523a6a488ccb718d60e4c60a4905982232c41c98c6889f713dc27d823691ff32446548513198123e65de8ba30a262e3247bc0cf040123ce5548619176123a60a08176831f15940c7488f80e60b2c320849d111e436246fc3ed24f923360eb84ef026923262c48d329187032489348bd83ba1e140c248bb8272040a457c199274922961c688bc913b43749a28899802210ca44bc38303e60df2449c893112e36dc1348db4912f09ac1368e64912739f4b1d8dbc900b380ca9f48039ec2378c6f547cba42a031231fcdc10c7e371c1338eb08c8b03fc0ce463f8c8a09a46df44ab97ea312c1c98c9088d7315c5ff8393193d0ed60d7891484fb1b44824401f91ce09f4122801f11ca187c4dc427d876a200c13e43b58236230213ec8ff116e09f425588df073a37549e2801f0da2219c3dc896b0116271c152427d91be375400f86d1017a02ec059863f048a20141868893076a05343e5862111b209f446188bb04f2020c03e8073010201fc178846b120a3ed2235c2791f6e3d3c7718e711f6a11ac0ee80ed01120e541c987368f9725fc4b0894b127224644e488f70ab20e1418983930f95224e05980bd048a0c346ea807d01020d6c9e3889312c222bc48888f7011639ca449c35b003e020431088c311b22294178827d04f23eca402c63f048a2de46ea93c5003e201444b93c7020a23a44668803112625fc31088c891271b4425d850f2436156c2ac889c900737544018899070e224a474c315098a49fcace48cd803e264c31088cc91bf129c31f85631375235e36d8e5691a71c1c4e848c180fa01fc94548b18976143c26b48a5848a22ea43dc66510f5228681790752045225eafc8804900737541c6838f0712249440188e88957225c2ad855d0aae255c2558970912f22842ac8553113a12ac452487b8ada10a4ad8485988464ed2421c5670a5648aa1cec39d11e62dfa31fc63f003d200e401801e900b37544984803a5d6091431fc63f11a618844d7463f912e007e4f0801f0056183431f84450f670da4a7a464584d609b4754463f8a721b8c30683690e0518963349044890b1b1c365860086c300d43128f3510861d4213dc657253905fe0458484810f01f40408e5c803f021c306817f04f6007c1b086e7017a02cc03e808124ba0d741878df30dfd0d86472801f0dce09ec05e80b3003200a4306830724ba0d741b0824b04be1736341939684fb3754460401f86d2007c05d80b3017a45c413d860d04fa21ec37f43618c1a54f213ec60d017a02cc390830f2a7a239213dc60d06c237541b2892d0df505fe05e80bb003e02cc040807f0c1a05fc31f827b1276538434e838325d645c429d893284f718fc46f827b25d624bc4e9427b805202f413e825f010e237c13589cb0c7e09ec0bf8ea3134209b400c80810c1a23e43288279070e0d64afc916b1b4a04a49cb89830aa6173213ec08711be09ac4e5863f04f6020413e92eb11f209e41ac8f8684fb237c306893313a61bac30e931b136109ee1b68053017a02ec00f80b3010601f4040807f22e205341b28f9d1cce3d047cd8f871dba032401a849907e209f413d93828c7f237c4e5808704d6014c05e80bb003e02cc041807d00e6020403f894d0c7e45c448e8dd5127605341da83931f123d0c7348fa91dbe3e9c13e827b019200d40ee80ed09324bba31fd3c702fd137605e83bb81760eea0bfc8d71162237c4e5808704da09ac05e8081005218341c4817f04be097426e93970cda18fc401872b100a23e432882792b361ecc87588450c8a1afc1ac83711f660e444c64805817a4bac3414803848a02f4059808100fe0c1c47c82791f663d3c1948eb28c7f22c44e580bd017602cc04089a10c7e253411381ff048a0c1c47c82791ed518fe2ab8389139618fc2e6864b0ca2274c97588f88c7f1b5447389828b9b19b438489cb0b9a26ac4e945cd8e124bac81e88f889bb237c4e5808704da26c4369861d0c9a274c25789a109ba38544a644dd8aae0e2438481ff28ed05fe1b688b1010e014c05e80bb00fa01cc03f84dd0c7e200c24c83f1100a09ec13e85cd123a0d941da894d072639a47a180c9006a05fa402c07d010201fc79e8e63034e0ca47534803810601f403f8e6d1d5e3d2231fc07d00fe39ac7a381a706523ab22e6c63f010e137403e807f0c1a17347328e4f1b2e0dbc73483cf11ce25344c1855b2c9917361f884990c8209f413c827b00a601cc03f80c9006a05fc7a68f3f10b2020c03f84771e8a59ec2e695a5225d) (ReplayFast.packedGroup 6 0xa0c07c85f50bf6389c73880270042001406287c30f3a0e4401680e322b2037c7128e2b1b620f0c13382fb0d121a142eb87970bfd39c60108027000a454a2ffc5ff1c510a0e1418e3c939303ec07c84a30942127471c8e331c6a4184b09428381f2388c0ef83910bf6389c07d85f5005a17fc714822b06de272414186411c6a00bc0108027000a454423a49c981ce1ebc3c281888bff0dfc14845fb939217ea2fbc5f70bfe1b3a736c0e501be38acb1b8db09c07037c06245fb805a09722face6d057a00b412e8e6d0bea38f41688e028beb39b415e802d0bea0a4471482c91b8238ba2fac027057a0084736802f003600b419184cd04be17d42fd4e6d8042389c6cbc0051b2d36de250849d1c6638d40418870802b1d1c3f98749237a113c22c8e2f1c6638c416683ed138238a4115801501ce36dc16c8e3d0942177c21a4db7938238a48de8e2f0d521d343ca87470f5200148999135209a0f041498e25224209fc0ec836d1c4636dc10049c185a6270272cc2672bb126362eb898c9caf00149b949c787da12842eb84350ffa1d4401c8e1d1c4a271c7138931132638aa4e3c03907da12842eb84350ffa1d443fc905b138e38ac0688066938f00e470e8e2505aa0f648998da51c76388489c89c709de02949ab4e1d819e019a498c5d7085e19b47138605059e38b48de92b3055238bc714822b02a611647108e31065e13bc12b90ed1261385616594d6931b177c466d2d31c4d0e8e9a28432800b00146d889a91c4a263471b83a30efa387471088cd1bef114471948cd9bee389c4668e151cad38760028dfd926636c24c6c0051bbd0e8e3fe83a31c7600146d88df71c4e118c228845b1c6e38cc71885dd274613ac2778e3903f238821d1c98d000b001471d83a31c5e07b40fb81f303f6389471092871c72033c22c844f1c6238cc01c93a726d10e8e0028e3b1bee389c0e980c3059a0e8c71081f103f207ac7118e391c4a01dc0678dfd1c563964736878f1c3939b66fb8e2700ae074c4168e6b893e39a62278e329cb30f048994dfd874638840f58e25019e07e471c80051c7637dc71381d304ce0f0c6fe8e1d840e162470dc4611c6d37f61d18e2103d6389406781f11c4601dc0fc8e391bee389c166805703a61e3c3ca882d2b6e127c2eb8e1b1c650e8e6fb8e27065e074c1d19125026a388c0fa8e3909da13c46fe8e36874737dc713832f059a001471d81d301861dec3ec90b71c3a099c71583a3226538766fb8e27065e001471d81d30186182485880d11c5238ac4e0c2a9226900166fb8e2704d638740678e2503d607a40f68e211c4638bc19789c12386416c002874d00d5387670e8df71c4e09ac0e98e591c661774b0682cd1c5e3854731d0bd00d91d161c287449cb3396471a807b1bee389c1358e631c7238742268e3700da1d1c3a58773257638bc0fb81f31c42388c27692872bbd39666fb8e2704d6398c70e84471c6201b401c87470efe39641638e691c5139666fb8e2700ae074c86b80771c4607c40f98e589cd35074244822f03a6030c148836d0332388c2a481890d9a03b41bf81f71c4138766fb8e2704d602a47318e39093e38cc70e8e658e8e01b2731cdf71c4e074c0fc81fb1c4218247174e59929638ba72bc32f1c5d3876868877f0ee602bc6fb8e271c3a175c3cb825304aa38a4114800f1cae38841978e2f03da07ec7128e3910d213b42268e369caf074c06181f11c46393e1488e1f86da062270ec773015237dc71381d31c3a38bc70d8e3903f218247104e1d83da07dc0f981fb1c4a38849438e3910d2126c27496131c69386e05480af1bee389c0e98573093638d41fd9613129607c492d4e1781a6034471289a91b6138560e981f703e607ec710928726ce38e26f1c2c51bc527060f581e913823882701c3391c5d38062f8825e9bff4e8c718457b89d6579c2bd88230ff137f62268e329bf30034714843b0bae4b4a6fbc0c31f5a4eea6fac773138137ce19693ba9bdb175c9674deb85520c2a6f1c68b05f53786196825c904b20b4002965a8ceb018400f80c5251a0b8416b8e291c4e38ac03c822b104a034433a93189bbf25fc6d84ddd83f64de26edc0e51c5537660fb81469baf115471d4dd3a6e204d26e8c32f21621e843fe84ef2745209600f85db225638f221cc5d705b638a416a8e2b05c638f402a82bd259236cc41290ef0cf61a2c71d85f1087238ca6e5c3c3040d37260f18055065e002c87990f50f36003c12b400b8012002c8c64dc783ae076471083451c5d37161e7902c9b8343847164dbf8022004c09890c104a536f63fc87fb20b642dc098800f04a5037602d80dd018936ee1b68db7833e06726dac1d9058620b26d9c079059243ca6c0c3631b3e36046d2c1531c59367e0ad8e2c86c705641b14d9785820b1c71591631c510d8e0a883631c5e114471984a10fb60b9471e4d8182f60cec71783639c4a050c09f805d1c6e360405980b901ca037c7158db102f60f0c19e835f06c6389c1338adf15a6144481a8ad49b03050c09f805d065a02a44998db102f60cf419f83371c4e360471994e70bae111c2278e311c7644e4135874721a24f026c0c0a9015e12642508e351c7a020c06282df05b238a4715822b04ce0944643d0bb00d92ca6716833d1c4d27661fb928293a7055471b47db893e1f6c71c49cb87b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7625085fb8506388403b81dd0bef039c2fa8736896304cc7198e3d09420a0c71081dd00ee01542fa80e7065a17b47158e172c2e1d7c71487810f850e960be8133050638840108027000a18341d282e31ce2031473687470ee637cc8c243a5a922121430086c9020509fe07f81010bed04ce2288db1074a175c099832d050638842fa8021004e09fc713832f1c5e38b425880a503ae07747128e2307a249e495a8e291c5608ac1338c8704a512c61418e21026609fc7138e2d065e38bc2288db109620e942eb832d0bea00142f885fb0ceb4dcc71545fb88a236c425883a50bae17d470b826712ae1d722f8c2d705ba38ac7148e1704ce26ea13fc4511b6212c41d28133065a0a0c7108055005a17f42f8910f2c2e097471e8e3b1c5638a4170868b1c2e09b471781e304fe4b241c987c52c3512c64b884b1074a04cc19682831c42009c01680050bf602e433a8e3b04da09ac7158785a2ba389a33ac5f11c4e0cbc1338e2f0bfe38aa2fdc00504ba389c13582671c7638ac2f48db71c7912c625880a900d912c607380ad050638843a38773026213a40998005089a113c71b8e3b09da38e42e88e2b04da17ec25885848bf71d3c3e2874721a202a41d281330042009c00280c50bf6389c2fe82e12bc638f47178e291bc60e4c13f45fb874a175c09982831c420084002832f0f2e26bc71745d1850638840108027000a19d21d2c2831c42039c017844509d211446d885d1015a02a409890bd0749174601784511b62111c71880390506113c71d844509d238840738021004e00142fd8e3903ca04c42e8905b018e03443a680c51c5601ac16a826b1c4d17ee09982831c42008401380050bf638ac33ad19b01ca38bc8ae832f1c4d17ee2288db1089e38ec1418e210042009c0028e1704da17440eb81e31c4a38bc071919f0cea38f22e8c02f088a13a41418e210bea039c09890dd20b60004aeb41338266416c3a684511b6217447158e17074b111c89c8e3082670a0c710802f000a17ec7178785015a075c0ee85d11c4a388c71589a901fe04046d883a51c4e099c09984450be6038c71e844f0cea38ea099c2831c42039c2748132874b0b841d2478585063884073812e8bf70a0c71080e703c604ba2e8c2831c42039c2fd82d905aa0b5c1698e3d1c4e38bc714844f1c76176c98490b70ef6174239ad0c1261117ee013800510e10e961418e21005a07940ee8e391c46150407f85f704bd09fe03c82831c4217d4073802d000a078c13f8e2b074a389c16a85ed0e6e36dc71e85fd04bd17b616a802d1bc109fe13f8e23020203fc017802d074a389c2fb844509d2179c1418e2103c617d40738f65260d0e961418e2103c617d4073802f065e17b43eb83a48bdb437c3cd8137227a4c2213fc2831c42078c073827f0311179e196826084ff1e0c3a5844708a2113c7188db123d238ea128c7870fb21ec43c1879b04560cbc13f825105da461a141c2830bce38f416c8e2b05c6389c2f680f91c460b9471782df1c520dbc70b87850bea38b40ab8db102a601b4712874707861f541d045ed84ce37f22f3c785050603e4711807701fa03ec2fa85e71c560b4c16a8e291c4e17ec3cc87350bae1e5c4998db104d638ec42085ed1c652106713805709421d7c0678e251262274a39ac5fb0506179c71582d51c4e015c07c8e230f0a01dc2fa89c90ebe24cc71689391b6117ee07c8e230506179c71582d71c5e0b4c714836f0f0a039c2f7c7810311179e07e80fb005e00b42fd8e270bce38cc2fb8445028a09822f3c5fb1c4e385c4998db1094200b407d80fd0bce38b407c8e230f0a01dc2fa802d067a09842eb87348bcf09b471d8e2d067a09842f785e68bf7264c70b8785050603e471180770bea17ec71c84a3108236c44d08e331306176c6eb4983934238cc4d48e2500ae385c3b287c5137638a416e8e2f110a1a2c6eb48418f0a015c07c8e2300ee17d4311d0b521e517ee70b85f5003600b42fd84a1139238cc2eb844708a2113c7188db11c761a2c8f4874f0f8a210417c914f0c4517ee02b8e170f0a0a0c07c8e2300ee03f407d85f5005e1d943e290b70bf638bc4c18db113523894442868b08ca38ea4c1c78500ae03e471180770bea43cc0178e4f130638ca727c4fd088a175c3ae45fb81720b74714822b12664c546d885fb1c651e1614180b901f2388c07e80fb0bea00bc0108027014a02b40f081d503be38e47128e2f233e26a495a82e11c7a36c47158e2704ce17ec9988e328bf7001433a84fd1c7617b422242838042009c00280c51d363a9c71982831c7a009c0108005018a17ec2518e3909fa40d48a884b3258917ee07c8e2303aa3ab473980270042001406280c70bf6389c02b80770bea039c01680b10f0a26ec7278e289d5b3a9c71982831c7a17ec71385db1d53113c71d4ea7850638f473980270042001406280c70bf6389c07c8e230bea177c2508ea68507009c0108005018a0a0c71780fd01f600bcab986830bae17cc7198ea91c6a12b423a4ea99ce6009c0108005018a031c2fd8e2701f2388c2fa84991d4f58340ea8e9b81c63892739c0270042001406282831c5e17ec71389931c5638b419d83cf2a3917fe1358e2d237a38ea141c2830f0a03e4711839101f600b42ff81df01ce1f0e1b7818881bb0014134826b1c5603746d8428381f6) (ReplayFast.packedGroup 6 0x94471785ff1b8a0cb485f425180c238cc24c8e35015202b402f8e271c5a030405a860901ba0c2c71d82b507b6166c24484b6826b04dc002915b026904de041801f1c6a38ec24c8e68826704cc05480ad000a017c0308e271c6621849aa826709320cb47178e3500da40b43a683c10a860efc3ca92871c460db4103858704a104d67128db11c5602a405681371c4e0a0c71783c306de0cb409a8587222e081c00181898f261d2c70e4135865a38941e18db1026602b40028585067213a437684c5250e388c09a82370eea1dec3c087d90312461c1b682911c510dbe6d8813327750ce6002836f0b090a0e7128db1026e389c00281330506161419c836f8a8638d424c8e330bfa13ec12f4339800a04cc9438e2304a20db419c83be850704b49b14137826602a405680af000a21849aa832d1c5e40b41df83c106da04dc9438e2304a2161c8fd820722921e542eb963284a302b42c284e9226221a209bc005018a0de42a18e35093238cc09b858509ee17cc9894137a3f645242a085f282670b8c1728e2726aa38ba005c1331c660944711800b093e12642f38e388017094471182831c4217d40738021004e00140058e39087604dc1d280c501c645bc71293771c5504de21d836f1c4e002c71c82511c460a0c71085f501ce150c71a807b026e10e471e82e51c5e078c8aa4439826e0944711800b1c72150c71a843b06de389c0998e33050638842fa85df1b9211c4717864105ba38a209bc43b001638e41418e2101ce029470b8e2b0ba20b6416981371c7a38a43ba8801087110ee1b78e27001638e40998e330876385c7388e2b0ba20b641698e3d1c52177c984933f087110ee0998e33050638842778e3709d2002c71c843b03ae1664712443b86de389c0998e330be238bc21d82d705ba0b947158e291c7a01e411585df13264c6221dc5ed050638841b78e27087638b419685f11c5e04cc71984ef1c6e01542fa800521e61d2c2fb87350cea099c2fd473586de389c1288e230506388402a85f5005a26ec714837b24ee49e4957829307821efc71545f7849e01b46ef45f1850638841b78e27065e10ea2f6c00b1c7209442f68e228877002c71c82511c4610ec2f6c07b0bcf150c71a443b850617dc710436f86de002c71c82db1c520b8c71e80790bea0b547158e170506388402a82e11c5e078c3b388070873094471181331c66150c4408e3486df002c71c8e7104a2388c1418e210bea039c0108027005a00148f68e25018a075c06f8db10a8638d403d8760801700b40058e2706de0b846f0800b1c4e0dbc17082831c4207940998e3309e2094471185f501ce39c487a80791c520dec9eb436f9c5e04cc71980e7050638841b7914d0efa1ff486f800b1c4e079427880550bea10e487a8db31bf110e670b8e2b05aa39c21b7c00b1c4e17b47158e17065a0a0c71081e5026638cc278802d04c210e412e400b85063884005832f0be238ba005c36f1c5604cc719843b1c7a177c2f382831c42079427885f501ce39c400590f48be30dbc71581331c6610ec71e85df0bce001419693731c59179e0998e330506388407382d305ae38a4717832f0e6a453221dc36f1c560a0c71081e5026638cc27885f501ce0b6473890dd074b0944711802d00f20e94714436f850638840f281331c6613c42fa80e71c2e0dbc6d889a91c4a179c71e90dd005a01e4714843b1d49179e70b82831c4207940998e3309e217d4258c5df1326099221dc2511c4604cc71982831c42039c1b6837b1c5e0cbc8a69177073d0dbe70b82831c4207940998e3309e2094471185f5005a099c13285df1c7a0dbc03c8e2905be0e960cd829086df0a0c71085f503ca04cc71984f101ce4372132d1f5288e10ea128c1331c660a0c71085f500ee17c47158e1704a238e424f957084a30dbc71780270be238ac1288021000a03142f383a51c7a0994713828302fa52440998e331c4200bc00d875d09321f6c71a80e31b6224ec712860710c21a5c19693cf09611d761b78e2f0be238ac12880051c2e0a0c71081dd00ee01542fa80e70ebe1e043ae832d1c3e0efa3aec07704ca389c1418e2103ba17c47158e170bce175c0998e330bea039c87a8e2d204213bc1338e370bf705bc6d8436f8be20dbc71545f1874a38f401080270bdf00148ad45e7800a0e9471e8e2b04a2009c0109313018912c61df832327150dbe12882651c4e0a0c7108021004e001406280df01c636c49aa8e2484a30e9471e82651c4e0a0c71081dd0bea039c17282df1c5e38a41b7825103110e961328e27050638840ee81331c6617d42ef84a1074a179c7158e17134212c46d8832f0be238ba2f3c3a5026638cc1328e27050638840ee80e705a60b5c7148e2f06de0cbc43f85ef0f310e9673881331c6612841328e27050638840ee807700aa17d43b290b7074a38ac4c989a1262a20946d843a5850638841328e27096238b41978e2f074a395a258c1330eba38ca1d2c1331c6612841418e2103ba01dc2fa80e7065a39c439b4265805a0e941328e17270a38aa132c17d074a099401685e70bf509960998e33050600b42508e3d05c6099419083d9899a040a1d2c02d074a0b8419c825c874b0a0c0be9491005a0e9471d84b11c2e38ac88782d508ca44cc19083511b620f640678e24896338bc1d28e3b0bd612c40998e331c7a)) (q (ReplayFast.packedGroup 6 0xa0c71382c104aa36c41338e1700a6009471e85df0942271403440259c4203741418e27058209546d882671c2e001400a85dd138a4eac44588891c6a38e40578025087238a2012d63f23de0094148c4a708e90a0e14882e31c7a037412a8db1050609b471d8e2d089e118422c8e331c6e38c44e3829485070b6c714807905c238bc1718e3d057a385c12a8db105a61a2c71d844f08b238cc71884a100720194af5874703ce077c1418e390bce388a169c2bd05c638f416d8e2905c238bc1698e1704aa36c417c8e650ffe19e217cc2bd05c638f416d8e2905c238bc16982551b62385c250849d094638cc71a8e39089e111c71d8e3123d21d1c3a787c5110a0bec71283c12356067c8d4896085a709546d88e1700f2014c3208e3512d638c401c80650e8e1d3c3f987c505a60be444282fb052609e47168e250782054c71081e3105a12842518e331c7250748d584a729c22b2a169c68b0ce219bc71d844f226e38ca148c05f01ba385c12a8db100a600148718e3500f60b4c719829109320fc413680151c5a38f496390e127760cf416285d71c5e38840f190f085a7017c00280c5003e3aa2148c05f000a578c0628e29003e005471e864111b1037671580dd1c76113c14880dd1c7638cc00a8e3d05a6116471883ed04aa36c422c8e310072128421a87fd0ea20ce2169c0dd1c761aa416996151c4d0b4e71980dd1c761aa422c8e3107da005471e84a1052209546d88053086a11c487785ff09ee0c3c7178e2505a6033c1b744f79c66037400a8e3d094238ec14882551b6217fc7168e2f08c211640a98e371c62388427783ed065e078c6e94471894240ac11589c11c510f3e1698dea86c70b4c75b43399c3a0ce2148cded1c4e0374148434ba2ce2cba148ce3b002a38f42ef8e6881bb03742eb834b01ba007c00285db0bba38f471982d919c9037612a8db10522017c713826b11aa0a44030805f00ba183429d80dd06c61bac1a983cf00c2017c30691ad0c090d8e716829101ba030472b40dd84aa36c402f8e2704d6017406e8e2f059a0e92148c01f04aa36c4002829104d61e12148c01f04aa36c400283631c4e457c0628e29052210e6643879686c7007c002915c846f08dc12f434ba59e389a12ac25508e238aa12ac0df0696175c2288e3304aa38f42328e3b003e26a4712805b0016001470b845b018a38c415e82e305be0b941f68e271c5238bc4bf826900f208ac3cb81d91c6e21943d08dd10ffa388421b84e906c50d2e06f84511c66119471d834b1c4e177412a8e3d003e26a4712805b000a11c4715826908b6031471882df05ca38a4717897f078638dc56c8dd108720f82238c2551c7a119471d801f00b617ba1a5c2551c7a119471d801f00b600141718e0284ab119471d82550bb237da12ac4511c6612842328e3b08b638c41f684350ff642dc1a58e27059e095406f801f00b600144d08e2b1266388419791b11c5d095606f84651c76016c0028255261209a4714915f1c550d2e1a589c508a238cc250845b1c620fb421a87fd00b226a471292d31c520b2c9d88dc70ece385c9678e2a8697114471984a108ca38ec22d8e3107da10d487780590cda007c4d48e2500b6002c0028605008a08b401985b70c020d2c3758e21220e585c85681d71c5638a47178e171b6510ee16290f28873055c710439f873e06721b1c363028d0e7e1b6839e87b7099c70b90b4874b38840f1894a852b12841628e17052a38a403c83a51c4e264c99843a59c6e43849d88e2f067a388427781e311390a561628e17052a4b4c21c436f9c5207646d94295a662233200ace3b07b6386c71d85e91c66175c14a80df1b62005471586971c5a0dbc1d28e2704ce0b047128e170cda36446c9806d2b6e4eac3a3874f0f2a02b473590d10f8a10ec71c825507820f0c196902d1c5d0f6e14a8e3b0d2e45e21d2c0b90bd61a1214ace3b000a0f6c71d8e1b1c7638b400a8e2b074a11946d882c100ae0dbc7128e170cda00146c88d930a1601b43a6874f0f2a1f1422c8e3100720a542388e2f26b6031427b807f03aa388a27bc005018a26c409b90d688770bdc17d82070402195c21d447183b245ec44283c31b86195c103843b871e10ea14ace170cda36446c982e505be38bc71481d922f622141e18299052a081c21dc58b1ced0e9600283a50873264c713436f800a26a40718db106de099c1edce27074b0b8c2f592fe86df385c34b836f07b638a43a383a51c4e0b8c87343db935201b46d843a5a1a21e5c85885d702a6388419791491c5d0dbe4d48db101c61a5c002808105be58fc8b680611c4238cc0b68e3709de01b48b295e11c6a47bc2eb896b1bfd005671d836f0bd6389c2328db108b238c401c8e2d0d32389406780151c390dbe71d86970a11037600f8e171c560014031829110e238cc0678e251c4203742778e3702da38b206ece21003e385c715800500c60a444388e3301520294053915900be389c06e85dd1b7e36f421a433993963892148cdb1019e38946d28e211c2e38ac16a8e2705ae38bc197826b05b238f42ed82d31c521e5c86887470f3a416c052812f000601aa141c7e905062204714428387e212743f9898d086909460ed92bc826b113c71d801f00c200148a8941c826716246e540af826e38946d880a9015a02bc09a805f0266389c715869f1c5a) (ReplayFast.packedGroup 6 0x4ec47c847658a1a2e5a3b0c3a7063a489239ccb8d0e721cd23aec70906261e7a39cc50d172e1ce43a7c2f515511ce683e8b6c8e6b161c47c47318a524b7a238c05908e11a662889350822b143408a43e7860a0f9a33cc4bb0db64b8233ac1d70405188e3118a03070a2802311c38b070e289a304c38f071a2d822ffc38f07122d5a002c49d000917ee38493fa8bef0d94ac040a98a2a206440d87f30f2610cc05680a9040517d624f858909d610ccb3185148be71fd43a484330152019a2f8c4d3021906260c493cc8bdf03ac3b545ed893611b22f5c05304ce0b0486b45e98e4e0d941128f068bcf0c54940950e8ba319643278d7489f7011ca1144f7808e027227ac4cd0996411a26ac5270eed12c6289920888e3237c2508738887700f406581a32526061221cc02d0036092a20fc6610e4e40da20cc64d10950f6e310910905ea447a1e8c13f063a4fca1d2c62122124474139439f8812262a1b7c6b920810cf618a835b24490cee0a185230672096419d84c70886141a19dc35b067a0cea19fc5b70886180219ec04d008a05da19dc03302223eb219cc31506b6429a19bc44126350bee18a85b11fc50be604192b085ef1c641f142db8dd60d42169c6c50d9a0d4214ac30107c50a0e329860f0b521a3474e85c480db017c0364265897a591212ac31d01b9094e20f8e5a846b108c27186c9246d06de30f8b02826f143c08a41358d8a04a4b208133880e172a097c56f09c2115cb204115897610242ac84d481bb4884057d58f0b0902ae1c5944a814354246aa409b80360454a524069806640a420c9640802b1c6c38c849701b6026a009c2e5237d002e069843a801312349e19246800b0fbc94a4003891a0282000c001065a001409b8e268003001471380131c4209546d880090002000c063800b026638ac16282bf058638f47148e2f002a08d4b1b80691bea1d1a034d2b724ee159404940058002000c05a8d968003000c07180010006001471a80691c6602e409a40058026388412a849d09360012034c0131c42000c12a84a1093e038c002ce3d015e38e2000c00500023704713400981c6000a000c009000a004c7108003018e09546d880531b22364c0998e2b00d20f0400087470e9a1d3c06e87950f8a389417b82fb03ae23dc1038657105a155c1c78077036d00060048003018e09546d88065025e000405540dd87a238b2034c009000a004c710800300d20374055412f8006004c71080dd83ae3a6a055c0090006031c12a8db100a6188a034c0131c42000c06382551b6201e403b80ab1c52388c9ba90be8013000c12a80691b6100160018ddb000a09546d880dd04ce00241168e2681bb000c06382551b62004c7108e2f03c603743048e2681bb001409b4009800602e412a8db104ce097471340059c5e000c6ed80dd00ee388c004832d002638840f1800304aa36c4005800501c638941e1812f22321dec0cf87d9073d037619680131c42078c00180c704aa36c4029882d21e61e3c86f80131c42078c00180c704aa36c4029800b000a038c0728e251c5646141e191e71c4636ec47b406d845a2762034c2671bb5004e00180e504aa36c471582651c4e0f6c3c980dd002638cc27e8e3909ea38dc7158003018e038c71281db0b12081c71683c1078638bc19d951c802738ac1328e27058209546d8826701ba13a403687470fe643440348253002610da036c2551b6238ac1328e2704ce000c063806c84cb03740a18137800602e49dd40dd801600140a38b2901ba38cc03481331c560b0412a8db104ce0374719800b000a051c6c08003018e1cc2099c0e5000503766cf800b000a051c6c0832d0006031c12a8db101c60394712817b1c560cf419d833f066e389c71794e704ce0b040ec85d71355009628885131905000e01280031c66018406e82831c4e0b0412a8db11c2e014c0028133002a007c06282df1c5201e409b90f30e9647a42238e30826f04cc0018e3300c2001400a801f018a0b94717800503c6079c0ec8e211c72389427e894c826738f40018e33004a03741418e27058209546d8844f07b638ec428868b0bb619ea012c0031c66018406e82831c4e0b0412a8db104ce385c0028025074a38bc9468e29026638f42238e310072019422787471c7643442ed8796826704cc71c80dd0506389c1608e1704aa36c41338025074a38bc0018e3300c204dc8cf413381ba0a0c71382c11c2e09546d88267004a0e9471780031c66018400284a3093638f471a82e521c5009605680031c6609546d880dd0506389c70b800b000a36040a384f509fa38dc71c84a31c7a04dc8cb83db1c5e1e4c716815302663892001c00b000a09940568003004a13a46c0814684cb0a0c713806901ba0b0412a8db104ce385c39840698bbe01a2012c00300ba099424c80251c69099606e82831c4e0b0412a8db104ce385c13284b100d3177400a8e3c804b001487180dd0506389c16082551b62099c70b93311c7a005416f85dd1c521e5c3d090d10ffa1d1c21b80071cb1000e21780dd0506389c16082551b62099c70b80051c4238b401285d700d238f400a860d003e1cc424f8e39015e167414a80031c5e467c2c2816d26824d62001c267065e4f043ce90d120b61d1c98380031cb10a56277816d1c6d01a612a8db101ba0a0c71382c104ce385c998402581ba))) (q (q (ReplayFast.packedGroup 6 0x38d412e82bd017a585c90385d705c201c40228dbd03c6040c01983eb080a214c25285f90b2a072c8ee897f12a637e44d78d9f9b3e3b2c0668e3e9bf337e477e4d9f81a6032c72149539e1e254c6cf49af80b21284878488f9e563c842388f1a8bf3116c44789af1eda1c642fc488f9cc64774973854890a712dc39688518912549a411c43508ca011402d90e1215a0d04195815d08a2385c71b916b00fe020403e8083003e0a4c7988e4b1db23c9c775888f1d8910d6170947c868f08b4232845302ca05bc1a342e188c60b821a3c32b1f5a52bc24242e188ca116c116804500b611441709341266a45ac1a3959d27610d1e732941f0d3e021a170c45b00e2119422884af094e08b4022805b1cba517c8b5843505c2438485683470682472485090ff09f6208c34f8e370c0239c403f86c90a9d208e331822d010e0aec71b80c507a2568221ac22d1cba19ec883825d05c610d233dc6eb1d3510d622d8e5d28be114423284851c6601148b595c10cc608b483985d7095e129c344806300b6021c71b8e6b2c2e097469b82bb01860af48ee8585023643fc7548ea72ad20fac33d84351d4919ee77c8f131c9e3ca22bcc4d30be910d6251867b10a2214c8778823086a15e42c48f209d5337047468ed31da23b5c27584d31a0d397622d8465094e08b4022938527624b4caba835b278e56a48ee93351cba45aa753c1d903b63c4a752cf251e5a3bf478b8f2f09d616241e18c929d3b044c2714e9b862a44ea745d3b102963eb273bceff07863bba739c4eb1e0539c604184010f0d39b61c4941a9cd740a4b004df99d2e39347638df91dd939a63678e59899a3962732c4d5098e5022731c2190ad6072a72cc4cb0065395e2898afc9c9f0f0c47f440188024a0213fc43f04fe00ca6dec6c91b7938f677e8ef511be3bca71dc22d2aea4b4c9034add8c322b7271cc50f0a262c0a71bc6eb045a18042db87869c6b0d941f04e3382d2434a718c50f1a592cc682986fd27612b7e5988aa705e22b7a717ccaf2a3232f2716c0ed1ebd38a671490e1202138a6714901d1d7640440b48f8506b607644d79617220e4ec47e48fe7280a0f0c06a8e8b035200ec715c297232938a6194901085b74b3c0a582da9c4f1554a2a4e258e1231ca711c22b058e0a02710ce630261078e71081dd03ae078c79b4e219c4207540ef8ece9c433b0475e4e1f8c6e53d26ddcdbb14a6155c66e4e1b8da2443270bc62b272d0f660cd83d88f8302049de464589da23621bcc1f306f21912136c0d104da1f048f44d9f9b3e28ca02bc05500ae3b82701d0112bea3e8a6ffc045239537e601d80cd052e37e26fec0c3016e07dc0f591bb218537e607581a7216537de2b281d0957b560485083b695672acc55e8513155d37d68ce80392cb137ce4e091612bc137b69ed8557243d37ae2ac840928420e7a5becb7d19d219745d44b7d8cb619645be4de9a9f22ea43288d729bc714bc1294de18da6194c2fd4ddf8da6415a3e7c3930f9e36c26edc52702e5375e36c86190de5374e692864f19913746a318a828bc316bc2f04dcb872608726e4c25b2a75370e6e187929b8f27a43108a429b8b0b4c17088889b87437c46c4d9f9b3e291a6e0cde902ae3b52447c1a303aa032c4474dbf893a43d21e5c557079536f6081938e9b7715542ae8a789b6f363459a82f5198136c61c983729b4b29942ab8d129b3f0e4c5124d97a8c2156c2a98a3a986b34b42a98d64986730cc2898c349b27331c3258cc89b2332c43268cba9b0336243268d7899cb194c3258d74990f32bc3268cb8859b0b341648f8696531b1c283437186e60dc446c90c10f2d2b6607d8dd88dc31b745ff41218dc23072089c113024200ca0c3c1d5030d289e32b94be8ff719643fd401381c6004a26ac6e909a90b06160928494030754ad34189807206224e9c4732c3d272e328959a939301e4b2149c78aae47fa4e0c4992671206e297881a8fb31c943ec47db8e561f6a4ddc66920fd0cfe374833e93630ab484949af808a45aa4d5c0e5235d26a62b6950693430324b11499389d6579a4c6c05f2bc5260e28d922e803300ac00c497f80ea58724b8c05b2b69258636a94028d831b54360432186425572241c5570905255e32e94c4929b1934a24494b871a495249dc0d323cd006600c91a692731594aa149338aaa484a18fc31f28d524c606b937a91ef013484b41878196061a46cc1dd2c591cde130825f065a0af439b48d5852e58c2466c05d00fe07c481a488b83e64a3216fc2df2409222636293a89103079c9654127824e045c9c7487fa3a24faa43ec5550812144c91d48698246489a432c52f24550f161e293e890c321f4875837290970b8c9dd48418db6144c2a99068904b12fca29481b8242109427148198caa1a32403c72b24da488a3ffd29b0de5136e20384da8ff71564a2147db8ad659723ecc6e320f51f5e334871e8f870e3c32b88628f7f101ca2f47b18c6251e23d0c4bf289e45fa14ac72905291e7e32b949e8f3b36146c6866f1b151e6603a805301923ce23c3c35b2c06047c850418f8b06063a3c2c38f0116157481d82a68843108491b47778b6251723b3c61729d108de1a8835305c208da3b2d617240e0e0c17081f307791ce618a8fe28e6b1ce439a8b8d15520da43b2863117621a2428592df0e4a0c24ace8b45049e) (ReplayFast.packedGroup 6 0x2c7ec8f7b01a63fd47438fc303063d6a005c12d03c609bc7e7800b1edd09be3ce83e1111e1a2c1a384350a1e54e2005c055094249f42ec87f921de26bc82d800b01964614729410388b6001c07d815d196a058c5988087045a4e14aba954d2762097c15e812d0222030c71d811b033a0484969897f0206078c05e805b008a00cc1f5832724620f84714826f2002128416d888f0746032c73e42db8bf2034c25084ef1c5a1cda137cf711efe3e0c277888e82070a4c1228b1b202209bc7b88f7f1e7639847c180cd0942040a137cff30f460f0c7eb412181f608b422d80872762058c003812d2aea56a408d92d3270a011499a916b094e198c137408781f6058c116804500b6044408d895322d6048433180870176030c01993bb087e1bac71b83d10d3e5684253826e810f01144a9916b0242198c07d811b00e2021c253898d22ba09be8ee82ba810f03ec0ae804512a645ac0b1812127920c9c05e8dd5010e4eec89182da824301144a980fb045a046c0888123000e04b402d81210dd619ec1dd83a704de22dc429c01f137226244e889410ab639b23d1cf591ff23de474281dd19390eee003812d045a048433d825b0dd6011407d811100b60eec137d38f006610fcb1a86008243011407d822d08b604440918163196a2cc4038815d000e04b4031805b220e097485680bd05c60f84732938f006610fc3008d370dae101442984a51662441c85683e12c2e481c1268c8f024236dc3d1826f1c6254e24a9c0fb045a116c088812302c632d40ae8007025a0114031805b1eda517c122871924ea0fa468c825d017a3994019843f1a9a08b412e82e30b62180436b945f280a2cc4856824520d6481c1268d9f12a636dc13787a29b3f2cc4090d0ad049a04846474d4d996a03ec0ae845b1eda1c64a2f9405045a346412e811100b6011405e8033087e001c0968e65048a41ac856920724ea058c1f48123166209340318d4d0242116ca2f80fb02ba3db438c824524ea058c1f48d9196662eec1768cbe9a33116c003812d0cf61144a2f96351c2d32d60b280fa993b00f40d191948b2b143c6a0453f8dda141c9a086cd0a7d03ee07d859495bb0bb417a8bb890471b4c36a8d188dc31b6c37043a580f201d403d8e7485c30bd417889e282df14ac2b384e682d340a427240fb81f608b422d90e102d2001c096804500b605bc1ad836506d2585c883825d2156481c05e8e651cd611441d2945f094e12bc2c288231982353c60e8c7307260b82411c823192232a45708bd119023644658861f10f9208e4118b0d19ae315c6838d391a7e187c2e883850dc24e32411c2e10956143c7c084f11efa0f0c7ee43a588a2016c022822d08b6119407d835b04ba02f47358007025a39948709617240e441c1b4836502de09340318823094a323c0908db70db61e8c1378c1b18e234b4198850f2c0909be36d83a5159a09bc57847a3997e0e9457041218bf2048460d8c711b1a34b465f83930a1e3f6a090c121159a2bc45708b3504df2c0438483850caa235a090c26f0c421e8c60e8cc102422b746394c8fac2e481c126888f1a9a2c345ff8d4f0dba09bc1d287a317fa315464e8add8f8e0cc24a9c5b1048a180436b8d4d12a62b841788a9a92a70bd41d28c9c911f353464f82f51619208e07d835b008a585c883836906ca01c425b940522d619a415d8493230117e67f284ef1fbd14fea63955881f7119407d42e185c213c4276901485c3405c2779018820713bc95f40fb845a011402d832b062a097405e82e30205001e116804500b61194003814b02ae3a2c195958101f60c5412e814d2c06030c171833f028d001e232822d05c2001c9c293b125a6097caba954d1c761bf406185f902ba058c9e392591e160f844118f151dd63b1429f914090470f8441183471ddd208e73b8ecc8bf3001c2cacfad276114fe76c8f1507863bea21acd1f280e34aa1a3c68b196a2b7465e400788ca08b4022805b086a208c33d825d017a001c0b4815d0656040e242843f2aa9001e02d8045045a116c23288230cf6097405e8e651cd60af40619617240e441c21a83470bae0b840388e3508a234dc00381630222046c92c8b31271e00cc0f183eb080a214c25284fb1b3e040c2fc8eda820725fc7858595135e3bd2003c22d08b61194411867b00b611441a391071c6a011412e80bd1cca39ac15e9617240e10d42eb82e100c605d41b4810312a6001c29f888f0b2a3cb478f8f311e2e3a5c26983c3191a323c3108ad0911f3bec77a8ef71de63a3c71e83ed09a600fc3fa87ed217210342f88477033e47722cac0d30b2a0f0c447868b1e3a3c8c77583ed00f226ba447c9491b1a326c646850f111d165678a8f0f1e1a1654773453f83b23c547888f171e1a3bc4748868b09a634b2003c53f000d254e0ba8ed91d9e37047658e8d1db63b4434584d317e232341c98c468a7f07647538f151e223c5c7868ef11d22391429f868b09a606a40e88a60800f001c76d8eed1c9a3c5c77e8e97007606a414b83c32329001e4a98d9f0bf2001c78c8f0f1dea3ba474a8e49078600fc0d48e2a800f001c4d783ed1de5254e03c80751c81001e2508059135e002c003801107da1db47238e930352041a2fcced91d923b4c768859580f211c2081c22d08b611941a3817506d2208c33d805b08a234dc21a8485220e)) (q (ReplayFast.packedGroup 6 0x289a086c6150db20432044c22706b60222086c64b0cde1ffa044c227123e136c45388950da21b7419482450112043421188a30e6d04364a7806100be231c4be88ef0b1a18841ed86570ffe24a4336862b0c09022605a80c1060e253c02f805d00b6005c253863502c6255404f84af118e23bc32e8893134618fc1c582ed007602240458555021a1dbc3a680671b9a363c6f7832f2091225626d8227112a089c2978329247d229e113836913ba089c19484db123e1b74ae68973118e187c379886d10664d0c4bb48a3a90605bc828473780ba016c2978736912b0da44c0458d928623ba26dc58d095e136c08d858d123e231436e80b5002e268c2a985130dea21d44158895094e444404f8df6912b23141228895136a187c4704895848a247c462858d136a1b744d185130dea21b43fd84a712cd163648f88c5129e1bbc2c684db112a21b445189a30a26229c46d82ed11ea09144d6861f0ff6257c3968624914f144c2a9894f05e20bd445c8245119e186c1e292da9147228c26d489580ba016c817850b0a2622544d1458d924e247c26d89dd0dba16340fe82191346200e2a9851312a61bd22c6c6dd129e046c02e805b02e6142c37a88770fce200c1e383930b19200e4a783850b1b4c7c49e44db923e136c46289630b1a22cc06080b5061e016c03088a70a16253c11386dd071a22a41e687e110de1bcc30687df0f12156c02e880302e646ac9d989911ada232a401c05f00ba016c082815f036606e47658de51006077407680c91c4122a6285822700ba016c0fe896e914f253c1c686dd018202d402f805d205e44b443b81ff0fce268c1e38535061e3e4c1978ef68b1b258c4a788c509b6247c287902f10ee1f9c4d789a30b1a0e34a18458da0a2016c02e850f205e21b440889a324ce04140b9855310ea20ac9a384611156268c030805d29261634aa7861b0c2a229ca0288a8935f231448f850f12c6136c29a9347018202fc02f805d1f263bdc19783bd1fb5258e26d88e1129e0bd44ea4959814a019a462c92713b915f685e88d889b7249c4ee88b3123e26bc46284db0a2612bc4d144db8ab6258c817886d1022136c31784a712b1136e030805b0afa136c2334963939a22ca2bec0bf016a017402d857c918b26bc48f88b3118a258a2bec57d02e5231646289cd929e156c2858535205e268c4b6c87503fe5002462c94f00be12bc25389a320a2231428981ff12d9258e49389af094e258a4d7c94f135e0e3445949af895e414436a891f044e017402d896f0a1614e44ee88b3205e21b451589cc92eb254c817496f865205ca4b6c24f1ecd250628992f527d921f632c887c924f0da411348a38a6a016c02e88958432429239bc12302e516fe2df92448d33018402e85272b5519c61c28db0844f1cdc4a78671112a268c4a0897512da25bc36d869910ea20ac1138927113e07fc45195b2924f017402d898d134625b434c88770fce07f40b093c72b02241c64e8926844f225405f80b500ba016c16d822702f125d644a80bf016a149c4e582db044f046c1134941817e02d402e805b0a5e0b6c0bc811d044d225639b89850a6a2252338c7370ce22604495c52f112b048c16d47378ce21cdc4ee47419022499a39bc7411346253c02f805d00b614d416d8179020a046c0fe894112ea143c9a8892b1e0a3e7c436832f10221cdc44a497580ba01844ba93b3132d25d62bf89969283016c02e8741134614d40bc81fd05b604144a7805f069a4c741c895d31257143c9a8886d10ee20443f3909b11611d064a7805d00b6154c289892b03fa07fc4e58171135e04143a0492b9256144c2c38b81278e4c7436b9105114701848288f7500ba3b3427888a29257144c2c3894f12ea2cc45c083bb1216250437a88770fce228c08d9581125632761c28c8f87260f22451c94f00c2017c02e805b20a2228c7668f751ec6379c1c6934d22592e06289855300c2017429393b305b615cc08292f6966325d44a781fd03fe26bc4e5c05d00b6149c0bc49af80ba016c451898d823605c24bac5130aa6017402d9351097621b440884d7020a4cdc2a9851326a2254ea00887492830eec882491380c2017402d8dcf09e2382244ed5db1e0921fe18b950c903725d447790fb048a25ca3a0d3510e8222c239bc55b116119c699486708df71b8c3804671818219c431c80b5061e253c05f805f00ba0ef44ea891f11c20bd49804671a9ea02fc05a805d00b614e4abb887e8bf31934a3441838c96060a242c123122510d610d953087a3476ca40927a87771b6c36e890a87470e1c1c48a14868f1b2c36386cd0c0e538c242426f8a5e053684086cb0d8e1b3409183652142420c27182db04de02f40a691150df605dc22f844b0c0d0b6e02d936a84df4204366836504de206cb0184151cd509be18c908084bf19c434641e38ade139a0c1c66f0d19058e297823482432e045c7850f1705040e3208fd081f701fc9f140878f7a272a003c465000d003644e800d0745002e03f8e68800f08b4043825f017a016c02280fb08b64ec40b18007025a55d4ad4811100663714969938508a2101400596750916123415d916a80171144090822d010e55d4003812d01f605749d881630222097c0618e3b023606740f180bd00b6011401983eb064e48c40919385057a0cb4aa692d3196a2cc48ee897f0206) (q (ReplayFast.packedGroup 6 0x131426a497592ea187c30d8b32929b1c244a64997828a14fa4cac65d0f092646458898d820a3eb22c0c55f0b4a160434c498b882a044a4c2c2592b49179e48d85e693031c1c6ba497d8e0e318a4bbc3af018925d66bc8621164525ceb38855b14e525be3518fac92cf345c3108af692c70e3472a495f898e23ba4aec8551151255620485ca817f065418b887f017e07ec9294953848600ca3cdc55f23ed1e5e3cd8796929f085c08d8365279237fc0bd4171842e046c1b293c91bfe05c24a6c3872895201e04c857103991f6e39690448e671cac399421f843e3a8c40387da928b155c70d493d86b624f24a1c831108a53ba49ec123214124d627284c3098224ae121823d006524a605c904e80d315bc04c81cf0322471c121823d00d1249e13c874482d31b6c70d4017802e05a23e0c0170f8103ee00b80fa8a7f005c29f400b802e002a48fc0171cd109fe00b827e9237005c72c4913802e36f2485c0171d39241e00b8e6491ef005c47b4113802e044a093c017024d004e00b80129117005c4454787802e1e1a403c017100d0cee00b833a85f7005c17d42f9802e0be247ac017271d23be00b95128bcf005c2f343e7802e0f9a470c01721c5236e00b89d8919f005cafb48cb802e456a034c01700d1231600b95649173005c90847cb802e1f2a459c01727e122ae00b90e49153005ca4d48a7802e57b244fc0172c11225600b9602821f005c0874893802e503a443c0172afd1ce600b873890ab005c8d14829802e5552413c0172aa1206e00b91508ff7005ca8a4323802e0c8a3ecc01712691e8e00b8faa8edf005c9464741802e4a8239bc01725690c0e00b8302841f005c10746d7802e467a360c01723350c1600b83048d47005c44346a1802e411a062c01701891a6600b90348067005c019463f802e40a22e0c0171a6d16fe0ff93648b7b1b6c28791fc8b27193c46b44f584f21e7a26dc6db09760c4c26d85bf0b7a170c36044db8db612ec90486f110da20443ae85c1265511ee08d927087bf1564204887d0d661ad4750898a87ab1fec9ee4087810e4d0a1e9c27910a90dc61c2831307261b74198896106e20cca1ddc6dd1c35021e043883a85b712ec4a6414d8146240402384e4824b005c27a40c18a3a48fa05fc243011102d6091923e8113005c9df9221050e3962030c017024a555a00bc089002e0d9c00b8539002e1a844d1808900c21c9482a87d905b605343068105017e02d44c289c3136a499c2d48deb102a259c41b95c320fd02fe31b8016816b022400b907d132d018604480170a1601844d189450ae64a5c0a6954080c3022400b83670a1618fa02fc3650e563b9200bc01711c101767fe8f9f0bbe402a02dc6cd165100862af895c802f1dbc4d1808906ca24ac00b850b004257e498e95bf020a2774ae98985138654cc97e92668043005c293850b01120d94495876f134627740109581020a265c48f902f10da1d044c24021817e02241b2801713ba142c01085510e361dbc4d180c1077e0f940fe8975123d005e4ee876f01120d94495805b0d461a64030805d276600844d1851301120d9439b889f016a017c00b90070dd2158c29e8929013a25547338f9d011611ec40d405b81120d9402d805d02f207f401085510ede268c02f83bb27c24c741e986d7100a18344ee89530de10eee044836505b6041402d805d02f207f449580210aa21dbc4d183bb13020f544ca92671022209c2c943d581120d9449583bb1302246c16d810500b601740bc81fd004215443b789a300c24ecc2b9858f104e204426b84b909aa26fc12788aa877702241b282db020a016c02e817903fa24ac01085510ede268c03083bb276615cc2c7882910de40bc90b890687770eec0fe808900c2017c02e805b2af23ff47cf8e0d1e0a0f4c1358fef20ce0cbc278890a82cf12ec3ae4021912a24ac01040238e522572010c05b00be0224010802307ba0f7c402876f11521a8c2309578804702241b2876f004202d402f805b002e008c38f83d5100a173c125934902cd0f5606080b5118a0ad40b084db0615059e33484b6804302241b281671152229c44988b3017e1dbc2c2805f00b622e4135802108c22012010c0bf01121ca406080b50042436c1ea83cf0616481c149819d08c202241e0805d1e12115c3d148938112030405a80170046224c38f48b980be3d8c06780611f36017476e95c71f42118422b8995093e3e8c7cc861923c1224e1f482b511260c2a0b3c8b90112016c1b281671bcd22e6454876f1172229c05f802102c205b4ac0832b033a1b34463c5850a91231604480c1016a005c8e083df056a0c2c4ae91ca91731dbc45486a300b602241b28e0c8d47267cb29416791521dbc05f858503fa022402e805b02ce0d940b8416783fa22a445981672646244c4ca891300be016c23088b9100a188435189909173016c2308e109167022402e805b2c5d22a6030805d11524eca34cc08900be01741af88890d3122ae02f8f9e91531dbc2b989a30112149c1b2900713961b5c0fe89dd220a2612453c08906ca1cda451c661243108261c492da840b082405282048edf1dbc44ac3650111224e4ae824a8edf14d431f47378112017402d821713191a8629b863f8112017402d822502f11636309933c89b7198432f86a12a550f6e2b09238860f05f433842278cde) (ReplayFast.packedGroup 6 0x664a7f837d20de542a75dc3930956144c6304eb38dba565ca4b902f10da3a34055864d176d39fe25585131811220625188809a9b1bbc5eb86dd11fe525a17fcdd1095e3a4417f8eb31cfe26444ea80a113ba2e0428981ff1a9a1b44427929f0fbe446c55f4eb3871e0e3474d861f16c53a4609195cc9bfb2644482861f13aa26fc1c98abe9a9b196c613c6511ae92ace560861f184d27964c889d501422e040ff8513137e505c75949bf959a187c63448ab9cfe26443778c0d1522194460894970c3e2aca17fc36505fd0eaea2d946c85ff09bc2578d4d13ca0bfc25383ab198626fc74888aa85ff26446a6801f05fe441c1828dfd1d923aec4df8e919d220e1c30f8a0c9d7735344f28ecf1d7627f24f2c99113ca187c5114d4d84de3b2c1c783891da20bfc1b283ab8e520f8c1d583a91a990bfe17f801f240a3b1c1824ed19526187c5a74ecb9d963b3e2538cc29d9712bc7628ecb06ca22aa766d4b90b8122ae30686dd1cfe264439483e3215a0fa40f6801f1156181422081b7292d3b2e76286dd1cfe26441b29107003e0c146fe94971d93183428581b70dd211049a086069d8f0eac9034aab93222aac30f8bc69d8b26447594ec3943a15545104ec1a8ea29da75ec707183137063838a8a975f37042ad8bae866f1ba419b4973ace225cc6844b4196c6187c54a4a9193222d0430f8a909d771b7430f8981292d3ade2898b809d672afc30f8c109cff1c1ca088980981b2644606861f157131e60ff911a935b04644d64be18cba193c5d64b7799da2ddc5f04c398cda39fa5bbcb7718f21fec61c4df98da21bd46fc886c9d63154ca4b4cb3996619445b240d781ae0aea757c56710d13ab6120863e9d5315bc094959509c23a9e26186a09d4b2bb45528f4b13f122ee0cb88ba97330e3c5b14b7596ea15545cc4ea398b2155461b4c2d985a0e141c58b54985b2da41c38c2c9d4353846af8ca7180a2e7c3fd8c5c94a71c243838c6c8887156c2ac8a5280a30904a2f8051003e16c437484430d9e132446d4e9d8ab6154c4f84e9b871e0e3454a4e978ab6154c53e4e95888e1812749c55b28653a461c4838713c53a3e1c2838b169d3a366588d75175631a43fdc279114108861b283ab10aa08843fd4e8b8e523a2c1f14443803e18341a3844310513a2e1f28211060939ae384870716a5106e20d96749c8f39ac30c8d1e9ba7391430c86151c8d364e6c986551ba53a1e024804d03a139d61c58385152618845aa4e459cea391273ec7090e0e30aa73bc66723ed39d63258657175939763838d7e9ca7394c68785551991394e2a994bc9c6f1c1c6c44deb8c7e38da4c8cdeb132239747294e71805e1e1a4c8c9910dd60c546f5801f0c1a0d6c120824924fe22541fe939728fa4c6a736c391293939ae57c861515f92c1e734861515f2143c5834e6995fa143c5844dc195c615744f64baf8ab227aa567cadb159e2b446e08ad2962318645d749b59cd2395c30a89b51621395e72b8b149cd3188430c8d590a26347a732c241049218fcb004e61818602dc1854e5d8c42396630c8d829ca72ccc30a8b2a9c9f1c1c5974e4b9c96188430c8d1f0aa6356216ac2d51c9b03941854e4b9c921854588855315f1392658a855315f9391e8138aa49c8b35f43288bae9c8702e425b4e41870e2a5271ccd050c422bce71c8af29c7f096c3414e3da58241e425b4e3b93fa18645434e3782264e62215c01b085626b630695af003e175436486c3135937e6383884f1456521a08bc1172c81333e289850f199d37ae6f58df9132138d64fe838d15c138ce00f860d1c6537e600f860d06b609241208df9266a105c44a4e338fb222e42ea4e318846520a716cd5d0c322c622dac4230a5e16d23c2c6d10a26143c5338785199d38ae1af83af027e0d32714cd230c322c026fcc01f1bf204ec45c4deb9322197c7b68417003e37aa61fcc3f0a223102710c6eb0cfa096c301444b8896001c98d4d079a2614446834025804a324c2878c849c2f03d40bb4dffa946144ca534a6794ce2962485d429057516d630695af003e175436485b5121537e636586c31b9d37be08886a09bcf379c9e44deb84821e1a6f3c01f0c1a3796ae080130529373e1a9885f06a137362da811284cb147413244ad895a03126e0c70711ad36f61c5838d141936c65b18387184d30a65b283871851262e91f898b24a126d62898af88c47188c4da8389071e2d1a00ec031003a092a635cbb1070e31aa4bec70912f926464c886118c222c8c30c8d6e9b3f0f94b088d8f82920d32308c6110c3e2caa0c7c4c5031d3536394801f060a41e40624d378e52007c30683052bba031268cc5530ab22b9a65ac0b70b09264649e8990939b007c30686030c0a1b242dc85b702262732093c6c9024e04ba4e6d3d5088e138a4c8c975133e4f1c65a89cd095e129c52486f510da20444e589911701340625980c4996b12bc0db4c9d8ba233aa5c0cb010c3e346a0dbc1b715e6187c598cd011a112bce579851115e906de698850f0a2606da4cfc143133d2ca612188f4944f0b441628fda87670ec41d980c493cf0d3c1a983b1236d2776a808baa93b30e2c5a649d595c2187c65849cd8db6272ea818d3e938716140fa854c937f279c30f8a2c936b0e3431149af80c20742356c71d0e361ab24d6c8f709c9268e20a8032933f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144c2208527166250342b990688b2b014433e89f51aa6259ca3884c31322007c3068d051a7640bc4368875102220ac93381050b2a321c1b2832b048620a61a3843f105127d6028861f0c9a2cb2356c6ad0c2a18844fa49f99a8218645844501898a15fc28049cb93f2272c5f449f98a2614445f349d5980a144c5f849cdac562a02261c0511492273426194050c3625ca4e6c4c30c2a27342a9855b14e92736685855714b9110e2218a5f0ab22942221c55b0aba331a036c44300d926fea58947d066d268e36e966e9273339c5408f4b174d22ee32595f28d5b27e430c8a84836f26440db8aba8cfb2644607861f15750c0e734861f0605181630f8d788b2b354c9a78a808987130c53085571a1d130e2a9855b14f10f9e58386190b2a347a19fcbeb0a1e2fe2181cd170a1e34ea136c6db0dba2fe2126c6db0dba2fea0dbc619182504e666a864f1a8d04be30f8b14824f05ec078817881435994062406d99921574530405180da0c0c028406d8142014400f860d027215bc0938129126a04bc22386c50d9a130c03686068273014405089910c1a04e40db869f220e273474a86c52c0106de25984a70cc6242cb0b823d2b4206da09cc317048612cc2538663003e08f409c890b050a3404841863f062e0ca445d89a32c0106de30686ad036e1b0c4e641b78c0a4f5430184472a3d028625380a082e3481c44b83bc81430144122861100a20914050899102e212cc25780510c1a0914050819f0526264459483b71bfa08f412682fd0d3e0f9c88791130b7a06dc9ea8e8910f23862126c051014212bc2598b29048618341228293003e24e4062867d0b7a093428581b708820cfa126c60d0966007c062867d0b7a37f44c883b704da183412684410a4e0cfe19f9528849b09344c886e10dea21ac3e38ec513aa0cc44df426da7aa09b47ed49399322014411e82430142007c306893900c210fc1a390fe927302841948938965318344c8801f04860c5c11e8a27165253fc929843f032200ca594c317031a225c0f682ad25c5289e9d29207031a57bc06243e78dd211041f349e58b5e059a4e5c50f17ed244e68385132a2116f622880070c09028625980a08607091430841978cb2331a09cc3030552225a050c051048a12bc3088b2900a22d444c8801f13ca04e433e80c51ba22e044e589d5014216f41c681ff0fc20f241c888ae8273289c12183170cc6007c30684a7013a0aecb0b8287050a1814062843f00661a8c09c8197122652443014a27862e2d4400f830306c6225a136c2e90d12183430293d5088e114480d9013144e09b470c49e59ba227541c689e496a30d946f34b2980a2091402889911652184259bc6a32b012ca6293801f0c1a11045988e9309aa031409e867d1652507a598c23d0b812aae55589f695d730a41c5838516a12aae0458aea8857310c2ac8c36846b3a3c6d841179a622cc2028c4af046a2aac08b84a719ea5514a70959700a2264459b924118d6186455483871599045e32f801f0ade5724211842b0d92045c45c4bed8ca233b25ccc7d9246d28f60f284a30f310f66a0e896b08cd08d62578bed155608d428583d8935b36f45cc8a3c846b007c306865f2b9256bc6e6823489cb26b42724c0d8e0e546c2898d629807348c2898d5c97db0f640288b3687b3014471d8e2d0aae129c1ec4a0f96ca283c1c58a3e96cb0e341c78b6497bb300c2898bec91e7066ca3343d99c760f641c788f287b333d44c89499248237e4aa48e5c864b0c941ec4bd9a6a631825bbcbe116ed2d067468c10966f38b42898e2895670e3c5ac4aab80a218421bcc37903e6253e92c832a80a33a4402842ff870e3092028c05128be105c17f9405003e22aeab686a080a312bc02843bf877e2f742ac8be8877f15542a98bd884fb32a42a98c9080a3014405085531701014625780508437559c5b6418b9812144c5fa406180c220a41954051831622ac17f94e11322565c10d8dff155601440128af302420e2c176827d1d7639fa10dc99105fe53840c588ab043601441df86b7aace56145b643bf93221b8437a886d2b2e1b4467a884e8437565c6618dfd0d6e1b744a79496841b07ec0fb8502831722ac17f94e11322007c10d83bf0cbe517c69b8417259a083412086a100c2062a4eec5b90c0d253e4ee8387137d0f9e34f94370c010efe4c8817105fd086e05c80b704360efc1f341718e52532410b836502e2253c1f2852715b12aae75b80a095232a441c58385166d2a465df8387167122ae761940505fe53844558a9115660e1c5a04a9187160e1476848ab85fe538476194051bfa1adc4ea8eb301411ade3688c0d15222aac44d83870d6e22aa759cb810a263aca761c66105fe1ca48224e938dd211048a24e279d86155c2ae8bdc9a9b3534532855914a935362ad855d1999293ea13855b0ab228d23c2ce9317d2155c50f42ff85fe1e14ade84a7095e293a4f2c9e51ba1293e527861f15cf389c573855713d51e1617f84a7095e292217fc01f05fe197ca2f8427082e090471988291d921e146a686229d8f0e347634785803e0bfca2f8427082e20a432f82411c661e146a6c19b20c51e1617f940519ea264476480512b7a565c25786e10dde3534a4b88f91a0e2bcc17687849d930bfca2f8427082e0d94120801f11293b1e1c58a1684771ba422084c50476) (ReplayFast.packedGroup 6 0x38bc1c68385139a046c10c931f1596187c632415780a2055c33e84e502af01443778b1b09860d1c0ab40898aca4c7c91981fd012a163c2b98088868f187c0288b3286072a241c78bb282af130c028806d13220d1c632831702ae2a0408d8195070626c49454157862e1c544c8801f0c1a0e3c1c68ba7195e090c137836514ea0c0cac08b37205e041408885c110da23bc40888b102ad0d1e1c28389195e0d1c540430b861628b41c78b4e86170e1c1c48a0c849b53846164235a9c208d2097ca73071a3282036c991025e1854310806d156e26440368ebd06161834028812f0c2a1884271824d280a26fc5578aad11ae2ac2185c30b09c51396310861b13222ad2036c06d09c7130c09742e38a3e1402036c12f0c42393c27282e32b761c7442c860d0846501409786150c420934036801f0492259c120863f09c6142c573862113221f82272c4e5025e1884727451b8ab2333a272c2e3280a04bc310806d09ca346457a855515c513964c882e30c1a04bc30a8621049a01b436e86d1109e21b412086f515e60f9e19b94af29610b8e171830b8b6a14bc091871d24550b8e097862100a21854126806d164a1c1c36e851a849b192c5929405117508e66948c4b19224d4c5c6406d80da007c211884325e606de08c84c10d4101b609786210c2a26440368b2b0ad6086408d81cb23c63a1c29a94050c0e091404f927b104101b609786210c2a01b4595412f80a204bc33e899100a20c2c09781b7047238c44ea8c05280a2f8c2aa824c84730c2c27282e2825f16541f3830b00a227d43838d81025e1b74302811d210a378c0ab91d5047118160978a751d620c0a1a3c11b0c1a0d94a648217068e29e42208045009256b22cac3e70dba0c2c0288991003e18343de85950c0a5014729824d04ba3412302c30b00a22584383851a8b2b14bc754451b9c9626d4a4b40d982360d94a648217048a0c6418d82491c661c6438e83e507d2074416b80d887cf0c2c1f3851b1d22165228dc61107cf0c2c27282e30da21ef44b0870700a21ab4185851b0aae213c43686dd136a1bd2185c3e71d5e0f9c028860d0dde186410c856b0c0a2c6c374844106163a1c125916b13b9181602883e71322181c302461980da0144302ce5916650f9e1f380510c0a2cca1f3c99100a2548c29a801f0f7a0f9c08d82190ad63aa40e591e31d0e49eca468619280a091404f461980a227e472389610e0e235c252861887cf014436887bd09ca01b41f386ad1c8e258437a855b0e0e442a4b3c1292c820924756424d80a21ef412294e114a6525c0288a531322183436886b30dba093460b8b43179230e4a58431185660c422e0c03107fa170230ccaed0c3233ba3e9cb111549146e58a86191ab1139602884230482092400f863f25e613944c8860d09c6146c126850b0f7a1f4ca4b870712c113962a88dbb0cca1392271c42309c641942d9811292c3014459686191af91f4e2118249003e090431f92f30f7a014430685b1280a41946dd850b13451ef602887bd048a374a3ded40506e309145bc423995da187c67341579612187c69d406d8bae01444c886d105c6055c122940516f201c4303806d0c42393c5d787170f7a1f4c567823913da2abc57d8ae31532022ca69827b26a60a8c1c894cf158508e636887170fa608e43de8961156227bc54d8ae506e20bc413d808b158a24e61c885bfa99e0a8a036c99100a20b8c0ab860700e20914a0295231c6e01b45bc86d10e2e525c3f387bd0fa616fa303c60d04b916fe5bc8e690b7e143c5308d2517e232346648b8901165274176935305460e44a678c468b7f2de45368bfb1a8e326c66a8b9301165274176935305460e44a678c5282af055c261c6210c362c8a185c9670b7d055e4c8805105c601c40ab89cd0ab60c0e68b861f15f901c629a801f06ca089402f873305ae01c40bc823b02821a62038c05f06ca1ccc16b801f0c1a01bc53c832b000e26f4038843f0d460c2a11dc179024e37620abc05105c638dc33e85d713221bbc368860d1c5e0c0c261871704721f4c0ab85bf1af2187c11d8afd06e22b2a11dc441068e08ea2dfc60d132211041a38535003e16fc195806f047a052c483415788821ba402885351c6e18344b3893902ae4d04a0f947d0c0d24e602886d10c1a119c25284071d4a187c49c49678a6a007c2df806f02ae204e11e89068b7f18344c88441068e1ba423384a507ee090c21644c3894a4e72181c99100a2548c2618303292d130e0288d8089072e249a98c4685c72644306896704ba26444b3824914f20b8c310940500a218341228b790b62130c368801f0b7e0d9419581050222090435087d9087e170420284691c9e218c4418813101e120c4588b00890727bc5728b0309062a6a53cc01f0c1a20a23f0c6d110c621bc9a894970dba2ac22dfc05112ce38e41718621280a09145bc84c30da229e43f088630e0e2c4c4fb8adb0b7e2a8a53cc99110de4d448178ab085c7259c306899114f20976a58833705c6090412e4a79932201441268d0512ce50141228b790986268e71b949692cf130c02889910b2a188430d8b0f163a259c55a85131345165626180510cfa1b744fa870714ea1654a4b4a75825e395c289861f1a2d04be0978d5293eb01446b8861f16591656028867d0dba130c4c8860d28e227d44b38d530b2a)) (q (ReplayFast.packedGroup 6 0x59c52486dd004a0144383864d1c360e3430841679d221b7401280510de621b43e887070da2046c5948acb16222b9c33893e5114205f40fe81cb0aa20eec561864f0c7a059c6684ae78e0e3a8c5738c3696532b2c01283850dba2c246344b278e260f12565cdd5062e090c11e80dd92360372562c051198636f470d4a858ace14b409192d7043207440e5815714f30354a924a738726440a521ce6d240d28fe3278cea9477048c6f14a3980a21c1c6a683ba93d3382c70986411bf526a62ac8cfc8fa712ec51645758ab22dca214c7bf26550f161e28b2684373a8c3fd8b74804b1b7410d80250aea10a4242870700a21bcc4368245155a291c64887d31ca9106e20d8aad0e0e208472a88571d361d9c5b24821991a32243b38ad0885312bc01241ab88521304753937c804b15d410d87070dba014436886f310da3a4401289a90356091451c41ab9b2e1b743798875105621cc41f886d0e0e091453c8811048a215c41a89a324ce2b143b38a0f280a20844ab954b0356280a4d4cd970dba01443838245135227963f08e1a9353129c55048ed8dba23ae02892aa90cb1c1c51d4841a4ce06acaa5441b93d2290c3b38a3e82e7106c350416f823615ac10c81d10a6a05ca0abc16f047a055a10dc21b0aea19ce2b582190a6a046c0e881cb24f605ce0b98245094a03522c9c56b023a21922bac6dd00a21bcc43685f91961102e36e92aa84bf1c4c02886f110ea20ac43983b9033e1c1ca708a8504be1a343498a952b1619cc06982ef11d623b4565421b9652014436e8825004a1bc443686d10436321464984bb081631dca028ca30b5e1d742ba8c248817102c38385928aeb0914a70440b848a538417fc2ff16c1086e59480510dba209401286f110ea20ac43687070da2102ca02821b0236324425885750ca232cca708b5f13ca2d1a10dcb290816014436e8825004a1bc443a882b02362cdc2ba94e1043515d693881fd2b15102e59480510dba2094383840b0aea12c41228aa08aeb1c1c64195a318e9102e59486dd104a009408d8b37048a5384598824529c229cc02887070e262a5438a86f110da20449958841080e102c2b985751182092402886f110ea20ac436880b033e26a409288b92a6a48dc2348a852a9624cc4ab9194966f0914a7089bc945b02645164b3198460e1c5af4b2980a220940128cb1164b1b748c44b15962232c24b3c42912cd2c4636e8b0980a24622583cddf18212bf6a708c40836f21ecb228429036e396a573c64f07752b960269390959f2b3c5c34ae39546558c56cd49d29d60f1a551caa3165a2b24178959e959f52741c98c44933b2c743298b2c832f065c68a48ad933a48044564acb8aa6562c83481db218d2b0668888ee84bb18ac12e4a9595aa2b4454a8ac1070e12c2542cc8d049a2a12562c7070da227a456a8a3b15292a4e1c2838b15252b0e3838cc518860e141dd4abb84ce3f2a558c02f12bd2abe66385551a192ab6328864b16d12a9639689ba954319443278b5a953753845ec8ba2950b1c1c0288b691d4219442584a799c3659bc3288b6894eb308413c8b5c846b014411a8e1a94e72d6c1c38c1e94db338c0868ce694cf1c541c6838b26562822530c64f17c5295e328864f1675294e2aa83ba940f0e341c58a0694330e341c28a1893ff0e341c589fe94732d7c51c8c9314771944b364a37ab262d4a506cd7d05e22eb22dec0c9141904a623285bc80d304a403443df8a260f7a46ac0c911a90dbe358836e92cf4b5c4b34a358c5652c219bc62b066d274e2b189d2935300bcab6441b8b66106a411c6d110450d0e1a18ad8898313044d44a2d8aa6505250dc55324190cee374833a836b155c0da43c58e2a0f122f5c0d10bd512c62a984b0917b03b445e46438c96190a44fcdd5113d283601e91b48aef07842bb45f1807e17c220cc70708310dbe385836e940b034c6da457b893e15ea4fcc1fb2ce527d618a92309153523c45449dd97b615545fb49d594ce144c2888a56939b0e3c5c349bf937e0e3c1c38a2e937f2d4c1c48a10937b26f45ae8387184126f61c58385169526d650d838f1671268e3048a3a92c32d7c1c78a3891af2efc1c48a1a917721645b38387185521661c5838516a50b6e41082db17a20f5441acb5d071e28da16dc5bb0e2a0e2c1c68a0927260b6c5034821904228d41c78b5a90430e2c1c68a048fc33b1c52387d3871e2db23dec7bd16ce0e3c52047bd87160e3450846f5988a0e1464546ad870a30f233ec38518951866658838518d118561c68385145d184652a83d514c9181e541838d196118160ab92f28b8b2f942ae8a248b8330142a98bf08b6b34342ab8a5e8b2b346c2ad8a828b1f0ca4a3285ca8a3f358c2a98d288a03346c2a98d5489cb2fac2a98c0089872f7c2aa8c00884b34a472a8a8a868f51d4760855d19b5055e21284151bd5044e3708e1a81b31b444318e1b106a1acc36d86dd0b8a2fe2038c4df09ce1304089405182ae0914028406d84d23f4a028c34702ae01b4028807109860e3c06c86ac80e326440ab824914f250141a3805100e20d941958241022238cc271c7191c790d1e0ab8245068d130e3e986150c422a821a3c06d00a20d1c12694e10c4239d47208ac0868f215c3108e9b13c60e2c6e341578dde014458d8157068e2644038434782ae0144261806d0dde) (ReplayFast.packedGroup 6 0x21b43e8851302de2dbc129d3531865059e08b94e100a206dc012908504361b740b3421b937a144c097c2ff070a276208bc1b7004a1c1c0288117025e030452483bb0c9a193c10d824519b1086e2898245198904be08b81b7004a1b74028821b071a1bcc436883304a610c452c8a4d2cd609140974431871a144c205824514b5094e028850b024609149168407254e181a10dc6dd0436102c12289248437142c091922d080e09149538cb0822f00940db8051210a086c12286dd0de621b441982530862045c1708cd888634d0c68442538a2616fa10dc24504360e1436e80510de621b4419802504a610c42c5934319b1162eb3584d118b110c684288eb1a11094e0db85130dba009484288eb1a35086e0db8025210a0914476892482df1c1c3278a5282cf1c1c379816710da144caa3816e836f009438386dd00a210c40db87e10182292467a9208836f10c40db80250e0e0144a7090850436094c3ae8051036e10c4a708025210a086c129863d205e21ac3e384e90ca2528ca538b7916922a5c1898e9f0b162ddc3df89408c7b1c1c32782e1077615545c187fb1881094e36e838507162a4c5a68b2704a630b22c5d02f10da1f443288b49072619c49f293051d6910c61228431004a1c1c36e80510b16030452492090c9a28fa060c1230181162e21881b700a20e345928a82886309140288025210a10c42c586dd161233aa2dfc707198a1d722c5c7070dba193c17083bb0aaa46246844431836e1b7458484308a372ba467382f514d9134618b950488630e1408d88c1017e31a2170c7070c9e15641dd41b78e0e1b7402881b715420b84a2b87e124110b860db8aa1004a1c1c36e8051210a1bc443682e1241205bc63a855519090b8602886dd036e53843838025210a2a8458a8a950de221cc41f8253049a1d9c12e8aea84a7149c12e863515d6093c9d88fb0836f091458a416f8da2213c258855918ed059e3838c8518ea193c2aa8e1a822f1c1c32692a709a2386a012c02502ce05bc2528116835f2e342878b968243086423d41178a161b7402886f310ee1f9c43687d10f6a1c1c08b8245036e04841c5865126a62bcc1dd949d05da446c1c8858b04a6275451481af0b7d094ea708afd0a1e313208bc6dd04a64aac08b42538a16048c129416f82ce0b840b784310a3618f4328864f294e143c5b8463d804a059c170850b08620bcc0b7851b1472178e1c6838b140e143c504451b8246210a218c2e102ce1b7401280510de621b43e88707086204846ff838b26a60eec28d8a4929c230fa218c16f02ce142c211925085e708642b5811b23c629e40e542e1848a05be0b386dd004a0144379886d10660bcc9ce816f0862121451c838d0fa6143c1708a4a886305bc54281670dba0144379886d10664d0c215cd1b0a1e34fa179c4af02dd0b86b358a6882df059c36e805125563a4408b4167804a01440b782f302ce10c4170855b0dba1bcc43983b9142e409454642e185e605bc21881671d221b7401280510de621dc3f3886d0f6a08e65328b8d1a5a1c4438a936505e206bc15342358dba0144379886d0fa208e20b3c23505e605bc0b38e91004a10c425286dd00a21bcc436870716f210ac70d896310ae14d418482e11fca04343158a0e886312bc0b3442b80a2529c5038e1a85e7091411ac16f1d221b74028823505e6156c8c48a8285e71b748c48d1a846b05bc0b3805105e6107c11a864d0c9635e211ac6dd0de621b4383823485e705bc0b386dd00a21bcc4368707095e4e7411ace1b0bf2181a0b7c167043215ac08d81cb24f605bc0b3821902360bcc9388051046a2c9474642f382ce086408d856b039649ec0b780250dba0144379886d0fa2059c10c811b0ad6072c0be86711d220bcc2189189085510c601286dd00a21bcc43687d102ce086408d856b039605f433882f30c7a3a4438384310bc6386a31ec64d0c9e30da2f1c0510c320f5435644318dba1c1c662867d1c350bce0b38273843208d608d931e82cf0094748823502ce3a5c31e8051048a1b74379886d0da22e3453288651a25059e02880251d22059c11a863d048a1b7438387e11c3659bc3288b8d05e609cc509896d28fd0bce36e86f310ea20ac504934f171d09ce36e87071c3619442dd84770de621cc41f87a710da2044995840728be285c4b68a9d173616bc127901f0bc609cc1798431266525b636e896d0de5278e9768e9c8c231b7436886108c7b1b74028863d231225ca3e9c38d14c918f636e80512312355436e86f310ea20ac9a78a82846b059c37782350cca0b6e25387da846b01440128e9102ce08d4a708b11168108d608d86dd24e246240fe93e5246a09146218c590fa6313a0b3ce91004a1c1c36e805102ce08d4524824505b6188c31e8e1a85b700947488167046a091452486dd00a21bcc43688110e0e0b6c450ccf51c350b6e18b8dd50e260e341c58a0714ce101c12489e320c6066c45c923729aa284a11ace91004a0144383823529c20b6c31e875daa8a0eea31ec6dd00a21bcc43686d10ca2193ca538b71169212ec308c8a10c7a1d7216dc235004a0e2c1c294e116b108d612281679d22009438386dd00a2059c661821b14922b1416d8e1a8437330c38386dd00a25384592821b0469059e0b38e91004a01443088a490e0e2b0c51f83ba95870e3454146119d22))) (q (q (ReplayFast.packedGroup 6 0x3bc252808882b700945454157810201f47aa408981de02241498025012a055c30a8a3b02b6085436e80510de621dc3f3886b0f8e21b440887d10436343462d8313072619c4811833106660f2484781811c4606843d688b126d9086e02881ff2ac608720adc6150dba0144379886b0f8e21b43e886d114fe297c53b8a2f0a26154c3848313072619c4811833109b60ccc84780ed1c461f740984157812a0094044815702b62a2a10ac55b0aae34320adcd630dba07fc02886f310ea20ac09b8d2882af090c6ea80ef0ada048c84184c1047a18fc01984e102b60c92077c24501de009467c40ef8ba2009467c80ef00a2009404486dd0de621b47488157071a110c1dd86b9106635d41cf8d28832f31141cf8c6282af20cc5288a7f14be04be32c895481df09140128c7b195a1964077812f1d5e322c20486dd00a24aa2097c0ef004a31ec65689470dba014464c812f021f048c0ab40ef804a31ec65686590dba0144652887d191603bc64c851d024648b420392a881df009402886dd194a21f46458659128e1444378886d1066090c11e85cb0c7e101cb004089804a1b7402880950de621b43e8811b011215c404c9271039e07f40be867101de1c4c10e839118de49c410a8571238e289a077c245147649c410c81fd10ea20ac436883300a203bc0878197026e316a0cbc24524e208640fe85710132073c8e380510486064418b823d0066257c09b8d5124d2355a09bc5132b1503be2b88099039e04dc91a8c5101de316a044c02519f2022401281970caa12bc6c44197848a022410d8051004a1b7404a86f310da20cc08d87d11cc605f43388197021f421468a810f1889086e36e80510de602240128a851a5221b44198051032f25546ba4137832a3112044c245004a33e40449085004a1b7402886f310da20cc09b8d511a1a19642048234826f009409b86591ae904de2aa8089210a009436e80510de621b441981370a263454a8d8e1b021e1bd209bc5550112009436e8051032e421436e80510de621b44198d15021e311437a9646821f42144bd8317048608f4934810f15623472044c245004a33e436e80510de621b44088089004a086c69a81371aa1086e36e8051032f21f46ba4089848a1b7402886f310ea20ac012821b12f634346638d03032e1554288811b0112311437a87091c3508d62e58d5084374b5c2b7811d004a33e42e88935080e1b7402886f310da20cc2e58d74836f195440c954b2b9e1a4cb0582c503b64322097cc8b0a1e0f52077c4bb1435025665d80258dba01443838025012a06dc379886d10e60ee4170841b04be0994077812f0436192c4b19025142d086e01281b705c2106c12f809504ca03bc09786dd00a21bcc4368707151a2dec4b1412f8dba014437988770fce21b43da8707140e4e6c11c83ba81df02542528095004a097c132841b05c21b740db80510de621b43e884e90e0e538411a80ef0c9610c432586dd04360f140974235a9c208d2077d4e1033e1b7402886f310d61f1c436824d0ca251fc5aa851301dd097e12f84a50129097e0128095036e0b8420d84830e8651c4028870704be12f41dd89e312e512f60db841b1d8e120e04a84a5004a06dc36e80510de621b4170841b29c24214a3887d10e0e08d4ac3843189622a6a126c6dd00a21bcc43687d10e0e093424184b118ba4d4c5cf441b812a0b8425286ef15490f9e0ff8c8e81df1f441c9867127ca07543e886dd062619c4308833301de451a170c4a70129097e36e86f310da20cc3838a0707764d0c4b941b7812a00943a182e104be06dc1f38aad0c461c1c36e80511c3632442ad8a46836f097c04a81b705c200943a1805107ce0c5c6ea86dd0de621b4439883f0836102e37485b11a221b3c26386a087cf097c1708025012a014436e8743083e365c38387e11c3619445b6417383361a940b9425f812a12941708095094e2ab401294e10e861c1c36e8051152a1bcc43687b507ce097c2588b61184a13d4653425f804a02543a182e129c2129c02887070dba2ab454a86f310da1ed41f3821b04be04ba1f3cb5d191a26f453a879e85ff156ca0d42e1848a06da129d1d3129d06de04a84a500a2009404a8cb10dba1bbc3a188ff2311045e31583e6812b009408b80950012094c1708b790e0e1b7402889e48013086408d91e30012473a0b3c219023658f48f14095848a1b740b380510de621b44198025022e1c1c7578253273a025417083bb071a06dc303966b14a90b867578d4c812b094c08b80251d5e1b740b380510de621b4419821925ca046c73191e3012a0bfc218840b05c110c636e86f310da1f440be8671106630f418b8191047a4d0c087895f0a35102eb35921d0c310bfe9a18d1a836f0e342058a5a82cf09140b38117004a1b7402882530de632044368833036e21cc41f88470a46473c2bf84c508d25074a068ebf104259ac6554253895e045a0dbcc8d195e59ac63e416fa83a50320b3c1171d5e009208bc0250e0e01440db811702ce05bc1298dff14920eea129c051024621a42a883bb1306330a0b7c6dd02de0e341c586f3141621b42898833140e048c4c193431b7905be4d18513106a12f409196011306101c95389ac82cf045c0db80250dba0144a7090850436059c379886d0fa205bc17f82e104a62dca17fcb8326a62bf20b7c6dd0de6) (ReplayFast.packedGroup 6 0x20cc0cb81e317ae0e342fc8a2283c7046c51686b525562f541c29235178d065e9a18bea82c71b6c95540a3814604ca0adca3b0049047636c940517b90096010802502c615441df8e2711ce04740ad4163832e058c010818a82c70144010802502c61c1c9fe824514ad065e0b1802500421c1c0288123048a295c4c1811282c700940108163048a04ca0b1c021048a028a012c02100a200941df8e27210a04744ee86db247e0f6c28584071f5e130a09aca1911ad037648e8b3e804b1c1c010808900a200949fe818b00a20084012870701124ff42858123022648b42038b06804b009401080511d220372099c9ff1369037606e838d1442287451183df143d03765e98bcd17aa0f7c5e74025804a0144010811b01121c1c9fe818b27fa142c84281e3080e0362012c021004a028ea708a90804b01440108025070a028c0998243047a13440288133062e375406e413397862f145e383df178103bea1f8bea8147046c96b856f126a101c842802100a21b849538c10804b2f340128bd4812b062c9fe40898c9a193c5ef402597a60f7c4128bce8043009407780210266022436e80510de621b40b9870d0e221c5421240898dba008402880950de621dc3f381330e2a028c04480250432046c253931f15c504ce01080a301de009436e805102661bcc43687d1026a121422141358aa2086408d8135060e072a09ac2190b264c7c61d8559188904ce63d855d0ab22904acc8c8a8043008425280a280431b7404a80510de621dc3f3886d0f6a21bc04480250da204cc3de802116f2218c3848bb719f231bc5458d8901160bc415194d1078d00860518727004203ba099c0a30112002429a82f2814703bc012813301460d1c0b985b50aa6156c53b40a38112009409987bd01de1b7402880a3012a1bcc43688770fa21f9c0b9813502c60eec0cb8c5b173a0e4c10d9022832f1b7402886f310ee1f9c10e81970a262a2c0ff911b27ca2b2210ecb5307ce284209acd63062e05cc36e80510de621dc3f3819720c608746ea86dd00a21bcc43b87e7151607fc9b2911b026a2cb210ec6dd00a21bcc43a882b142206ae0ff8136832f297c5c38c7915f505ce43d8123035504d62b181728147022401281330f7a1b7402880a30de621b443b87d10fce04d40b183bb146e528c1c9902307920f1c0ff82991421058e36e80510de621dc3f387091cd628bc62d81ff22362b2209ac6dd004a014405186f310ee1f9c43a882b10da1e240998089062e065ca518163294e37fc831817d026a284410ac1ff2b15058e0448b7901de048c0b141358cba04d452841978dba009402880a30de621dc3f3886d0f6a022409987bd176e065c53b8b1319b65274176808b1271065e18b86dd00a21bcc43b87e710da1e248318a8b02fa04d60ff89c722362aaa051c133004a29040448b6718f6022c9f78ca50f7a03bc36e805115b6386c09a8c8b0a26255c65c82490c6a028c6ce41358246513c25f83db0146107422e8d9c8267009407780890dba014408d94e1117604cc09a86f310e621dc1dc87e7032e129c5518ad907262d4c8128c6c832f15448e3821502b756544554135994a154c2aa8c8b12ce31ea099c089004a538445d86dd00a204cc37988770fce04d42538ae2826b1b7402886f310ee1f9c43587c710da1f44a70819f026a0eec51b8313072619c48118331078e0ccc15f822b05320a0445e87ae826b5384acb413381120094a7088bb0dba01445b38e7d1c364fbc32b84a7197103be0448025026a065c3de80ef14fe056c099421b85320f1a0adc55b090a3452099c1a500a226041dd40ef811200940cb81350dba025402886f310da20cc077821b043a154409982390ab6056a10ec0250112065c11a40ef8f7a1b7402886f310ee1f9c43687b5106606940778551043a04cc126949d05da5362126c9f70ab62bea099c1230a5a04cc273421d9422156c2428b86834b330c20f9470832f04d436e809500a21bcc43b87e710da1f440448025043215ac08d91e3039605f43388197174a318c58e89b11485065e04a86dd00a21bcc43687d1023604d410c856b039605f433891e3010a1ed4044802529c2087209ac6dd012a014437988770fce02240128135032e29fc5d28d5103fe446c58e41978f7a1b7402886f310ee1f9c43587c710da1f440cb824d046a097c18983930ce2408c19883c90666423c0d280ed14220614a4e878321f61e5a12fca2f0aae316a126c0510cb60eac5ce8b5303fe372a11ac7bd01df1b7407741978f7a1b7402886f310da20cc10d81970e1a154411a85b512c6154c53b4235a10612fc2c7421b8cb62eda0cbc05125b104d636e809500a21bcc43b87e710da1f4404480250236538442c813518c625f45d283930ce2408c95283c702fa0a640fe8e1b0aa2072a09ac089004a0254a70885902361b7402886f310ee1f9c43687d1032e15c409a821b0e221c3411a82390aa6316c1c9867128f64a9211cc6dd00a21bcc43b87e7159e2bea11ac051173a12c45c3421b804a022404a94e110b21b74077870b043503be02880ee826b1b7402886f310da20cc1b7821b0e2204d43d0421d96a62454564421b8dba0144379886d01562eda0cbd4e110b21b7402886f310da20cc6618825032e386c10acaaf0ab2154c66d41978d721c240cb8c3a81df0dbc70d4089848a)) (q (ReplayFast.packedGroup 6 0x16ac35646a7976e0e3c545466b8cb24e0435386dd0315186e6ae83df1a450b9e173866b0c36187c2578aec8cd719ac17386a597ca1b7482085ab19f119ae25786a485cf0b9c00445c594ca0e3464842e785ce12bc4ba42e78b8a1b7432c93810de616ac43688330b96101c204866b046e1cfc11e82431a522744173473fa4be1bd64e68a5e8cd7497c22145c5895e196487d85c5046e19ac11e8243183228944918c150b560e249c08bcb0dc20c5c1b28895005e1bd2335c66b0f351cce512838f16891c9e317813289b3102426c470d8aba08da14cc6590ca60a62005c6cd001509fe03f827e8df70e346f646f58056257a05fcdd5017d1ae616888808897117c22542219baa088221dc1d508751ab66b183df1a511a9632c865319f919f61af83a7052911761b28732846f0dbc22e4145828a08da09cc1390a1e364a336c7071a9104e609c864b0caa334a09ccd930a1e04e21e8c9a91a590d5e1e883568c7b155492446238e122b3230cc17b02ee07ac0a34615870e2eea2b6c56d168918460c780088c17182c5598a3288bb117470d460b870e0e2450b45938b262b7a0e8c1d1133917962f293408c0b18749a143cb871a0f2a2c9cadd197a2b742c945ff8222047c01942a185de0a8227ac65709e917e64a193428bc70c3c48545dd98be31242868c548ba315542a98b6e87d3046c10b836507d237dc188c049062117061c287ce884b10949fe45bfa84a57c2212c4251c3516d628588a48b270bbc5b5458f91ce262a2c5cb8b172a14345d0456f849218ac414456d9ada20f43b3452d8a5a2fca2b3c659199114b62968bfc8a63090428d452d8a1a301a28ecaf3162e2c2c2868afe8a3722e45cc451188465802283ca7b14c6143453744f585de1ffa273c56311450d1e1a38466897b12f45228389185d13966ea9207115e0a1440d44e19b0e19349ef44dba816499a268d30b092d130e36990e887cf0f9c6b944c19a8634842868d5a897b0e341c28a30896335242878d2887771bbc19283bb0a1e2582241cc9f0a1e324222ec6b305c110c674b8da4884b1b6436e8bdc875731742a98c46860f0c1c5b583070755107e379886d1c36512c3298bba883b48140b843e18aba022c9dc423984722ee43298ba887ab0f841ea441baaa64faa1f3cc6704f22ea21f0c387071630ba1edc4c728790f565ab838516d50f4e1e285532976147a1a3c0df096d0bce17983471aed0f266308ca907263022186c2d906190f1669693e71a510efe11181788777178c1c583ab871a28521d1c4a108650d1e329865919f50cfe1dd8c10866714c427083318e361c02192ca07106904762a4811d0a9d0c1e1c7838b14890bce32a865319d10b9e31f860485c31b4ca0c42a99312143c4cc42a393a6158c90a8032853333742898cc88503363c1f04273870e31ba132c43d08cd098636986d51a2d097e3378d6e849b29741c78b848473195c32d8d76846b5264379422b87fe141a030c23d0486018210ec3a30bfe28c2081c1031ea1086e37488f50c1508661c7808b2ac1042e074810a83c70b9c06241d18c9a192c58f41979bb205d2099c1332791063e6ea839a82e70a2c14780b90186227a0b7c85f259e0f8a0adc7250df5054e0a985db0bba400a0a9cf9b0bb23e9209ac2ad070504ce9758de48207040c13389e882073ecc0818fd8823b122423a40efa8e64822049c3650125037611d83e481b3441c85683e2812b375418b891e81271ccc02f82d71c99022615494ac800300dc01a8000804b1b243628ecc804313c480140098012008460c40098042025401280090145009601284a500420374049800901b2022438380510da203bc0998e1b2a4652645eb8b45146a19b439f400981b2009404482450011044e2bf91cf098a05ba077c2450111036606c80950042028c06c80890e0e0084028824502660374a42811281bb12bc01240d9811219cc0124095890a0092049c64b14c1022601080250112121404a80a30012154410c811b03a2148c09084af012648742bf91cf098a063c1db941d08ea2384a06803104c219fc15682b305cd028e5fa855b144902560108c11011201442d587110dc24102044c095004a0084028808901b203740518bf481bb03745eb838d144903765eb8385243a2f2a044c08901b312940124089812a1c1c0108051011203749fe8e1b01b20cfc36d8bdb08122f9a06ec025004203745ea838d070a288c1398bc681bb008402886e10b56022482040a3960e30442048be4812b0094091802100a2378c29685670246139c2038eaf0e0e022406c8eaf150a04cc09a8dd5021d00960518095004a008402881730f0a0914a7084a70b8203743db886f0dee047437940dd81ba154c5e98b3f07a62f1206ecb3d179e0f4c5e140a380a200840128095014628ec0c540a394761c4481f84e4812b0094010870700a202540b98245014603bca028bdd0db2386c32880dc81df00840288025012a0914051870727fa129ca42409582b6054c010870700a2065c077864d0129065e0a980210e0e01449fe864d1821054e012802100a2028c0ad819701de272c0f1851317a6243c1c6838514422f1408d92712556090cac081530db208f44838bdc83c72f3c484838d070a287c5e1811b24e24aac121958102a6204ca5041978dee21b44198197268630020cbc6f710da) (q (ReplayFast.packedGroup 6 0x111c4028f9923ca4a6414982970b762b947c340b784663e7c3a387f303263e9406f8df100a6036c733807501c63d8c0728f91016e1264af09625140a13a427585d71f2e3e848a484b50b0908ce0718f6303263e9413e80e51f22036c73380df1be20eac755844d04650eae3a48755035247ac1a4c8d505260b7e16f8f8684fb076c0ec81d71f423e5c76e84f31bb908ce7cd874d0f2a1d1c3b980df1be2014c0718f6301b6399c0728f91018e08cc24c86ff1f3a09f427484f31dba23641a1c5431e8109f66ee85431f2e3d041e191b884671d1c3f98075140a3e5c11984e91bba3e843df814f1db908ce219919d2bc20fac7cc8f9d090e11d20c9c0e51f220b1406f8df100a6036c733803500ea038c7b180c71c3a1d1c0c98fa10946076c4164193818e039406f80db1cce038c7b18df1006a38743a487551f2202e40c98f41034623540468f87052648120c9c7490eaa1d1c0c98f9901ca3e4416280df1be2014c06d8e67006a01d40718f63018e09f4502882d1f2e075c76e80f9012211e411940918122023c14b819f256e3e1a13ec49d0467150c7ce419381ca3e4416280df1be2014c06d8e67006a01d40718f63018e111c7cd84a108ae38743a387f3140a20b47cb81db03aa075c7d08f411dba02ce06f80e302f603e4059819309d213fc27c843307d623da0c9c0f901be038c05b80b323320d0c1a488db0a8208ca011c27d0756064c28f82790a4614043a282ed004610c472440238a020cb401180090dc110c6aa286612bfa10c21d5c5230862064c14994e10a020cb401180092a8a0eaca78853e8a4710c40c9829329c2148c28086890862064c14994e1065a008c00483b704fa0bc41c9874504f21c2c18483691f9509f6011827c8aa71c8497845018a0221ea291cc610aa6312a1e9d44523bd0efe1948fca804755141df94050a46008c1dfc0970861008e2a88023186a154401183d3077e064c310868f10ba21bc37b8dd718050efe2e883bf08621c941f443bf886215449308665012d064e0c984312a8a0efc16dc245012d064e28082db0326002466542db832610c41df866905b514fe624855318bd064e0c983be8a034f1c21841938a7e091428081930e22154c58c47119602064e0c987110aa634b2388cd65032710c4aa28551242a064c05f87110e2a187413e82f510fa0f24a6f910290fb187438887150aa612ac88187df1066171c2d5851e832702640c986e7062a0d7411e88db00c211cc8ec487b97ea154c604453f8e4214fc2a8924a8a7f10c48d0853e90d714e484f419183b220b209ac317032204d4ac648698daa1c5a42ccdab2c99215e14282ba85d3129414c41b98116197438b89950f1a0ba485181b885034f5cafc8359045e0224abd828090870e9c93995f906b24b4c04482808043403c0108f0a8f5b0c5c3d6483d89d6264c3fc881d0a3120d645c96749033309c5d543338246206419948298e4640c2347c6570d1d20860a795788c531b8c31444f58c4213d240cc6cd21111e5e3cb8caf15ae0bbc5b140018002019a283c9d50a0d100e32f840281ff1b3c11980ff119d100e23a896b0805204eac892369017016403d849921e51ffe2258f6c8ff732bc54081ff1aa51f761c5944c8fa74f1c352459b932208da23ec6d528690a9e369865d10661ed4427932f08fa0a9a15cd63d0572166a3e7c6e50e051f1e27e927a8f7f1dcc3f984f1093e22649b442b5856a0c223d7c72320711eb61be82d702e11e8636986d515ed1e7e02980591c111e6e25184a11ffd1bfe7cd849f1f410b4e1698338848f42840268241048e1ce2314c6290dfd1e5e3cb82ed21291e5e54f82f1163d1e2635890a08f0b4b4caba837c8b670b5c9fa42478d9216cc0a2423f847e091c01941458dda209c0a2803281af035c485473f88e61cfa3b3c6370df91d0e32b92dd0d1d1cfe26585630b0a151a399c67f0f3a3f9a26ad60f09aa5672389c99f16351c2e69385531ac11b8658b855315fd1ac63738721285a1c040a786b08d6b14e484e46b1862a373a356c38d05c117466b385531a5d15d667f84091a5d14fe2e88575170513560a184d5120e09644444523a41e2c621dfcba30aa62e32169c0072c0d01be291814309aa110416988891b8a083412c853f018a01bc1df46a58012062e028818b0e52028c2dd841f812e0fa20c5c0a30d4a062c14cc72b07d1062e13786a5083e0a640c5441f8d4a1bdc43688332686107a353c11b06ca085c1f491cb0e363a1a0c5c41f29ee062a352c0a30b76025e08d8365042e025c93891ca8cd743141f2461b90ea20ac43983b910da202c90181b6883f1ab467c42e78c3633ca104c65b05c1028e00485bb01461a944ba40a385ce107c33586b50dba52643708a250e86028c5fa84a503161bdc436881109ae04141b295810e4e2f2c10495228cd74aac13786f310da19ac20f82e71516147c2538d891bc2028463746a5894e0b9a20fc66b0d4a4aac20f46a58d661ac436e8b4518122894399865b0aae0b8220fc26f0d4e19ac352841f06de386c74b8a65128a344a20fc70b0e22107a352c4e705cd02866ea83170952215445780a08cd71294173c5bb0cd61d9c2dd866b05ce1c4c35242e78b760b9c39f85bb0cd6193467c47678c3e2bc2335c0510cd600223aeccb7071a2a1a39fd451046d19ae173826f0cd6) (ReplayFast.packedGroup 6 0x3e6c0b28f9f02963b7427784651f4605747b1800d1f221aac34f80630252054c7d085031191003600a8df102963b740ae8f6303ae399c06584511f3611947d181651f3e01d40988f99001a018c34d8fa5058a11c2006c1d71f3613bc7d086ff0f7e1624006878f05d6081a031c0151be2010c00284a7010611d429e8031005e4d2428d801c802b399c03a81311f3200d402989a101921d1c3a587f3002a1834230844f1f3e3e6c4c983ed1f42018c09984b70d521a5c7c88fa5058a1284879919d03a64cea099c04d13421d243aa80c902623e6401e8123004636846d184771186023c9998293071e16ec32d93911f0e0a5c13887a510c5018e00a8e6702623e642278f9b07da26843a387f308c23e7c4c98123006a018c25b86390d2e14747d284e90745018e0268fa113421d243aa87470192014c0988f99007a01d40028123004636846d184771186023c9998293071e16ec32d824b0a8608a41188f410e5e068c0c09087158d00560888fa31cce26843a387f30192018c002808302623e6401a8015100a01340998159096e0f3c23b88351f0e230c999829307d60c241b5895d00a20f9a0acc005026205647cc413380c620147d189a10e8e1fcc00281311f3200d430f861d02660566253869f1f4a237c09bd41d1f3504ce25b847711860a4c184836b1b1900567d180631cce00140988f990246041401a8da11b46013400a85bb0b8604cc4618293003a4e447c382971f220a44028830906d62cd2099c08308ee102425b8af513da022c54c86a302660fec56885b508cd00567d189a10e921fb40648f99007a020c01180351b46005423b847f096e1a24409836113e62c3c57b8513242e04dc0d68e98802b4ccc20883eb07da1a847cd8b0f089a3e7c2868513160a53d45904005802a00140a3c14f1f3d00160988f99002a052c6f8803902b2001473381471c3a10c40e18f62828f00147338035002a052c6f881311f323e741f787470e9a1fa43ca814703f207ac7d08f63279a17b40cf847709ed051e0028e6702b23e8c00f8035024600540a581310a16119c0a38159002a052c098850b08ce00147338df11f32067c0e18f6303120eac7d04147829603c4a3790db0d460c9c402843d07fe14743738146800b05647d1801f002a052c098850b08ce37c47cc8f9d07de16f44d080c908f21d1c46193330fd20a4c2dd804d02924e447b18f8703460a5c0028f411f223e940f882d910e1056600a814b1be204c47cc8f9d07de113c7cd849902c2399c4d0847902b105867ce844f1f3612640988f99006a00540a58df10072014c03d807d02c2067c0e181bf1ec63d040678e1d031207543a38fa1105a07e415e80c482c33e742278f9b093204c47cc8035002a052c6f8803907de052427b8f6308ee38740acc7470fd211b200acf9d006a3b7400a8461089e11947cf8f9b1be213bc16f80df1cce13dc23b8df2802b3b747ce81591f3e013400a415982623e640b2844d1be23e6c24c816101be57846fa8e670ff2201482d815921b505862268f9b093205946f88fa300aa01ec0988f9909d213c47d08161033e0e54a9b8f62872b00e400f8055006a033c0eb95cb22721d1c3bf882d1bba0af47cb80c5072a07d49488f4082c311347cd849902623e640b28df100723e8c03d84310e8e1fccb1285d702a637747cb81611ec628148978f90802b3b74285801509d213b42778fa11f361144a9b8178802b3b747ce81311f3200542288f9b2bc21fd43fc875520b623647a084a3033e06ec0df8f631cce00f4065935c894711447cd81311f3237cc23b847923ba399a00ac50b1f46007c76e8f9d02623e6401a8df100720b7c21887470ee623647a0817903d247349e9889f0e52215425b84e5002910c66f8806b1342201486d8e6685bf04c47cc8039033e16f473381c3037e3d8c7a0857d1c3904c622b845b088e3e7c6f88f9b02623b74277896b1f3a037caf08e670ff2595c82d8159837e0562098c96b02923d8c2238f9b08b637c422b8f9f1f3a0b7c0f88431033e06fc0988e671f424cec06f443183e2595c73380df09d213ac2c28fa085bf3e74091845902923d8c2238f9b08b637c422b8f9f1e820b7cb2b8e6701be068c27484eb0a0e3e8437e841a85bf00d422c8fa3003e05247b18f4103aa111c7cd8f9d0932116c6f880cf08ae3e7c0cf81311f4207e406282bd26761fda098c4eb05be4f32008c7f30ee610cc0088130878705746f843ab89fa16121a4c06302f10b7e3bc95e0851b052c6f8423382923d8a0acc8d91e81039627780dfacbe2682063c15d1ec502de5008f408167052476e409182b23b7201ac0c701b6037c7338df1006a019c3a487550e8e1fcc06f8df101b6399c01a80e31ec603947c880c7046602dc05681db03b207540eb8fa11f2e3d0476e80f90a8602447ce84791f3202cc0c9c4471f3502de3a687950e921d543a3877f01be37c40718f6301b6399c0728f91018e02e405b8eab035247ac10088d505260f0c7c3828d045e3e5c1b6927723063d0205bc2331f3e1d243aa87470fe6064c7d280df1be2036c733803501c63d8c0728f91018e02dc1d58f9b05be11dc1ec84591f32264c7d0843106920232218c1a306850b7e4618293052e0b7a1d5c23301be113c25483d8816f1d243aa80df1be2036c73380e51f223e7405b8f9b089e))))) (q (q (q (ReplayFast.packedGroup 6 0x3aac0d380eb025904c60028eab1e82069c6f880eb134204b63a387490efe1d540c280051d56069c01a81df1f2e1e8c39b8130808f11dc243848d025a3e6473387570eaa01d406590df02c23d04228804682c3001475580eb0875011e2a18f9b00b2001475580351f421bfc0ed80470ebe55f415e8edd03e22382099c13308c637c2099c1611f3600147558035019e06043a3874d0fe61e54099819f0352399c0c3d3c3013904ce01a84571f32061c25b84611f46237c7d2869f04fa02147c888e100aa04ca0c3c5870b2e080c0ed8fa08303033c0028eab006e019a0b0c4631be2001405b8eaa80c7001475581a101d63e7c031914b007a37c2096c0051d5611dc24693611ccd02460028eab01d607543c18184810b0b641728f9100aa3e5a031c00514023aaa02ac0d322d1000624f8587010600147558035010a00ec02a8f630b4207a407d8f9f057a13ac04880a503ce07947cb8edd05ba1cdc07c8f871f220a5c031808d033e06741b681511be200043a387a90fe6464c89040639f3e1d5c877899300c502467cf857b00c725ac7cc405580ea127c02c80051d5600d40ed80cb0352432c10182bd0f26238486f81f11dba13c4abe404f800a3aac2c380eb03c2069c0278f9f0b423d8c0c387910f020612027c0051d5603ac24f84eb0aed011e27584f101223e7a00ac16b1be1001600280551dba013c7cc814b1be205640b08f62800b1d243f680631f36013c7cc8047002a001401a8451094a12bc2278df109ee3e8c82f80391cce04b41f583fb087e3e7423c8cf1081d04b60318f9b089e3e8c00f80551dba03c409686cd0d8e23da096c0631f3611446f88035002a001425284f71cce03242278fa3003e014c3a687950e8e015476e858702923d8c0c38f4123b6233415e81811f4204b412885451f39060627e87c7088a1bac4f3412d800a157c02380631f36113c22884a507b2151a02ac12d00aa06046f88063031311447cd4181808e0d2202ac00500aa16747d0405580aa3d040238f9f0c8a416c3a683c302c3005400280351342399c2d1946f207213da02ac05502c23e840f28181002a05746f88005044a07a40318f9b006a168c07d82bd009a44a473389a101921d1c95e8f9d07f6214423a4181808e04b403181651f35058609680631f36011c0b0816588a205e20b0c59d0009056601c8e1c80c7018c252800480c7013c7cc8015006a13dc73380631f3a11e40ac8edd029637c44d087470fd227020acc0631f3a00d400a84f71cce013c7cc8479008e3e7c2778df280c700d400a84f71cce10bc0238f9f000a161c0318edd09de056437f859d1ec60d0c6e1818680c7011c7cf804f1f32052c6f889a10e8e1fcc4c98fa10a86018a0acc035002a13dc73380471f3e013c7cc80050b0e13bc8ce87f90ffa20743a88519134237c423280511f4504ce0f98f96809f011c7cf8015000a161c01a84471f360164b2b8e6700ea013c7ce849908b637c44d080c901be1d1c3a684e909d613bc3ca8fa11dba16740fc8f630836061c7a0807f24b203141d982bd03223e5a027c04708b637c41fa848701060054b2b8e67088e3e6c0278f9f13421d1c3a687730f2a207409984cf085a1a8407880f31dba3d0427788d88267011c7cf80050b0e589c28a8edd09d605247d085431e82061c7b140b3acae399a023c535000900560598f99002a399c0e18f63037e3d040ea8005033e161c0238df1007204a606790f70405011e22880051f3612940598f9902ca3e7c00a8e6703863d8c0df8f4103aa011c0cf8005006a027c15985871f22034c101879321de264c15c8fa08167005473381c31ec606fc7a081d5033e001422380b3018f116c6f840b38b0e033c10187952096124449782ad05723e447c386ff139100560948f4101663d8c0638df1002a3e640028133028f115c7cf413380fe03240cf8587006a26843a4874d0eaa1e5410193cd03b23e847cb888b0d8204c67c388d51f2104a60598085000a15aca0940b3833e00140dd8f41016607742ce85a11f423e7c32287750f0258a2063c015007b116c7cc4015802a032406580c71be1005600280151f3e00f476e8165033e161c6f885a11ec619d43c9874b134100f60a38015802a3b7401e828d00c73d04002858713421d343ca8187046500f600a8edd033e06ec7b1803d08f23e740a58df10312010e2a18fa0807b00f4006828c802b142c00a84ef09da3e6c7d08005025a11442ce8178802b0014285821f007a067c02187f90eb200540478f9b08ee11e4a0e8f9c8087067c002858720b61e5446c86751e8206ec7b1401587da00f42c38993086e10cc7d085d7015a12842ce8fa51ec63da414989ab1f220a5c3b18f86801b268406491b2800b046c0028035001a123427b400d802a37c401a812302ba3d8c2288f9b02ca3e7c0a58edd09de11947d18043000a020c098800d096e018c0948e390266352c30e86171a7a501426041338f62415438186c32cea04cc0ac8d3303fe29aa0acc6130c2e1fea099cc970c263252094c9ef0a3a2c0c82a81ff15a5018ea7a93412cea1c4c58d853b004a2b02006c0151be211447cd81651f3e00d4091814b1dba13bc0988f9907da11947d1800501061a246dc800d0a3a140c2a18f4111b21dec3be87c50ffa49f47d286d70d3e3e5c7c88885018d003600a8df108a2) (ReplayFast.packedGroup 6 0x1d1c0328f9b23c213ac3df8f9f1dba1184029804f1f463e4400f88cb02a501960028eab006a11342278f9f1f4657a400f8edd009e031202cc0a700b237c40028eab002a3e6401f80011f3a003c24d80670e8e1d343f9881d233a3e6c2268f9f0b124a2202cc0011f3a00547cc83ef001e0014755845108c63e6c2bc8f9e80a700d416182bf058a3e5c7c38fa50102465a01ed05b0e9a029c0028eab002a3e6401f8066802b051c00a800f03b600147558589018e00dc0944015800a3aac0cf81a90165003e0008f9d001e12647cd80150077111c7cc40159f4200540008f9d001e12747d28f9f000a3aac01d8df1006e38743a687950e921fb4056803509a60fbc206847708f2399c500807d1e8207d40628085033e50a201dc0011f3a003c24c8188801f003c7d2803b1f2e076400a8f9f1f4200047ce807b000a3aac01a80591be200dc0678e1d007a1d243a682c3059a1d543ca8f910f82014c0fa8e671e820aac0d085ef20963e6202cc00f1f4a00ec7cb80151f4207f400280350122016403282cd011a1f0204ec7f10ee102467d0801503fa001406580d31cce3e4403e88cb011b07e40ba4065801e3e9401d8f9703b200547cf80011f3a01ec0028eab006a43cc3af882d0fde1d543c780531cce0104032819f013a11dc228845b1f361b7c7cc406583b200047ce807b0ebe1d54416878f00a6399c87987ef00aa3e4422d80651f31014e0ec80051d5606a48f5805504020a4c7c883c1135500f6029803c801f00ec7cb82d103b200047ce807b000a3aac0078df100a600dc067803da15e3872007c03d00763e5c16881d900023e7403d80431be2003c02cc0590311003e0008f9d00f600547cf803b1f2e076416880431be2003c06580d31cce3e442328fa300ca1fac3f988df031101960008f9d07de001475584d3007e103423b8310801f00047ce807b03b20b440218df107de001475584d3007e43cc3af91f30eda1fbc3d5878f081a11dc23c8e670082477406a819f052601548a58f91001e4ae470a8f868087014c06790af02b100ee00a81fd000a05ec0028eab002a3e7c01d8f9909a63e840008f9d006a010c7d293950dae399c03f84790212011e0758f4080870014755803b1f3200fc7d081fb006a1dbc7c381fd00023e7416580430d8201fc03e8f4103922464733888d08f21d4a021c4651f223e1c16580011f3a19047cc8fa30d16062446f85d90ced00ee06380cf000a3aac01b8fa103f600d43b78f871c3a1d243aa803b1cce06a404688d505263e440c082d7226a3e8a01dc74921721d1c3d480051d5600dc0fd80350ede3e1c0008f9d00fa412cb2b86d70526067c7d28e15001e041a00acfa1089a3e6c0008f9d000a3aac22b801509d213ccaf080651db900560008f9d089a3e6c24c805900f6001475580351f32118c2308df11f46033c89c801f0e8e09f441682bd018a07d40fc8f411dba06841ca400d8c5a154a000c001089a010c73380151ec6001475581a900763e6401f8001026611dc023800d1be1010e246804280cb4174adc4043802a3d8c000844d0265005601d8f99000200d400a8e67091a168422684b71f36118c23080591be23e8c02182bd01223e949ea815311be12844e291e1014a0192048c48d0d361a540e3818680cb37c4877806521e5010e000844d1f3600ec7cc8083000a3aac01a82f9114e45b47d086ff1e823b7427880eb00864da200ac001002a05ac0418130802b01d400080051d56055476e80e90a863e840f288a7057a02447cd86ff09e2005486e4091889a0002031d36909e2010e3be87fd233900ee22b80018002399c24680011cce01240218f99000a3aac01d8f4101d600047338f9f006a02740cf914b0ed21dfc0318f63030a02940ee876b1dba05446f84063800a3aac7cf803b1e8203ac8a5876d0121010e00081611ccd00ee0008e67006a123401d819f030d00ee01a80011cce1234a1480011cce150c7d0848d1f3e06f47b184750b12001475583eb07ea0fec7cc8f9b09a613ac054400180023d8c05b8fa1068600047b180051d5606a4048876d00c50006041803b1be22684000812d1e81000601d84690002010a01dc451007a3e7c0a88edd1f360fb40028eab09a607f401d8da11b4603a427780fb026e4674056810a826f134c01d87f50ff21fb485c881d081a452c28a855508fe06c484340fbabd241744c940b788d200040028eab1f3e032c0ed81a90b12080c22d87931f3243bc4c98188800337c4064800080cb03441888f90802b032400a400180023e72027c0051d5607ac0f880b71ec500067cf80051d5637c401b800100ca019c3a387f312d6013c7cf4065800a3aac01b803508ee1234244848b1cce019c0068747033e06a40d387d50ee63d8c7a095e901f64f4c76e82bd07820f5c8ed8f9706da079c1d04001894a3e7c0028eab1be200dc00080650e8e1fcc4b5804f826e3e62000cdf103221164402844706223e6c7338001009e3d020c8cf9f000a3aac01b8f9900ce1d1c3f98137932604da0c0c0c7000a3aac01d800d134221e423b87470e921d343f990b90f2a06040c88193a31e3d020c8cf91052606447d2896b1f3a064c1f8927c832300d434f82d9061a4b0407d83c10b0e08147b141818526001414b8f87045e56041474161806a123c7ae808307ea0184966412d800a)) (q (ReplayFast.packedGroup 6 0x18241ef893d064906065d58b231aaa32c454181ff05da446ca7e821882ff0eb44bb41698cc60c0406b93c882b700cc191964a8273547448541318c560cdc2d88015066a4bea07dc5a90c26082206ec85506fd02d61cf86bd01f5011e1b387250e0a18e406e87250e0a18dc09c8131016a4b7c0238b23255a20e440b826f02fd011e0ad909d276204c40b48047181105a639287050c6e056c84e93b1026205a4392815b213a04e409880b525be4ab441c80ad102e2ffc933826f17e905fe5868b1924ce2c020b4cc11008e2c8a09cc139026202d439287050c1a09bc0bf86370b5205a46c08d2d09b6171a0bfc7250e0a18dc6bc416981ba359209cc1310e4a056c96f909d17f64ec40238b3282631c9438086c7065604c40ad81231a4504c6392815b25be3514392815b0e0a183405a8637027204c20b1c40929ca03ea098c4bb1ade35740988839102e03ec2528cf28273499c40a88371ade04c69a18d7e81bb0894392870525be427423280dc816b1c9438086c7220100d60ba84b1006a058c6a48035026200249e380b500a2120c538838d283500d601a842a826305fc285845d00be0b5c112872b0552160201ac035026206040bf84af027202d402886d1048a19b404983bb02d229c466b888f132900d60bf84af030204e409880b50a1e546c01a850f14ca0e3c12281ae830312940bf4131826205fe4898175824609bc7d6800882d3386c36d8b96816b02d4252816882d74f1c0044169816a05a49e382990011058e028816282d302d424280b5094a353205ac0230a1602d20b0c81f0ee105666d3904882ab52ec6ab41538716196c3da83b525b1051e4c886f2827b0f4ca4e413785f6091a099c31506fa4e94ac0822f25a6066c02685e682634f1c339405583b20152033ccdf00cd004600d801081f7156426c40ed8aba03ea06dc38b01d9000e06d8002825b16e44c2412b86be1d82094c2450c210466473802281df0144077410b8a1e19e2084c4c7045503ee32e817e81db195c90540eb849214c2072d2512a89037e6ea8a2681ab49ac29b90330b4a119420d40d186be4022065c6550c7903261ae8788818f22c468940b7882e3db2059c2fd10ad02b69d8804681530da419940a7823204ac29840a58b56130a048c6370f6502362aa861a810b2aec702402d805a23ca03fc1531c05019e42a837c80cb0a2ca4593d880c733046b381ff151d0166118895280a7090400287d904ca1a82027c28507520e02025c17d07224c5a023c24f0001011660d8c150cde3062020c3630f5900f670982671fb100eeae28e12806f4ec4000403580a205a2013d47f173a195c6af4015802a0cdc123801500020cb400284e900fe0204039807d0106007c7428e111f8240147ac80c9058e050c0138f09202207740768dbe804f02f400a83370d0d005600284e9045a00542eb8441022e0cb43cf802700fe020403e8083003e3a147088fc1200a40047ac80c92c4a12643fc90ef20b64c3c78483451fe6077c6d94027802a16c41168739022d00569d892c7017a091a002c015000a0114298801508a2149c22d92370d921b2c9a090992ca1005600387b3004e005420b80050d4100563d98015000e009e12283390c22278200ac527000a011445c88350baa1c6438e8451068e15fc28181510b490046013802d132d003e1b2800e800b116c0028045001f00bc013802d1129001629384510992001c19b87b3027a42649a09335048a19fc1b28309001236142c9879d06aa1cca000c01100760014755803d1be200dc008800f1ec6113c0008749134201ac2188e67100a012400a4001800a3aac0208f9f09a600f46f880011f3a0fbc01b800f1ec600d43f690b9081a11dc23c8e672852067c0de8047229501062268010807b1144008c00f1ec600440a88df1000a3aac01b8041033e00f40008f9d1f360fc40078f6301be17cc73390b9037a064a020c03d001e3d8c00880011f3a3e6c1f880051d5600d40a88df102aa00dc7cf80df1cce17ccb2b87ed1f321b7c23b9428807b003c7b1801103d63e6c274803d1f3e13ac7d085851f3600f47cf84eb1f42003c2ce8f62807b003c7b1815500233e6c0078f631dba00f400884ef02d63e7a008c0011f3a3e6c76e80112bc2001475580e900023e741f88499006a1fd43fc880120b611bcb33936911b259541968fa11e823e5c03f86d721fa3d4201ecedd1f3600047ce80051d5637c401b803d0082578201ecedd1f3613a427884ef1f423e7c00785991ec500460028eab1dba03a40008f9d1f3612640078f6308ee00f47cc84791cce00446f880631f4207bc2ce933b007e4674020c7f90ffa416c3a889592af900460028eab01d200047ce8499001e3d8c02091dd126205ac0cf8f411f3e0774277914b00221da201ecedd1f3600f473380c700023e7422b80e51f3d00f676e80011f3a3e6c24c800f1ec600147559657037a3d040ee803d1f22116c6f8803701a2051c277806700221d1a01ed6570096005615b8494801f003c0ed80011f3a001475580151f3200fc01e804f08c611346f88f9b019e019c3a5880a809f3e7c0008f9d00f600547cc800f0936076c01e80431be2001475584d307de11442fa8f9a807b003c02c803d1be211442318f9b09d63e7a01ec059014e0af40028eab002a3e6401f80011f3a003c24d803d00ce) (q (ReplayFast.packedGroup 6 0x7c21388270dd616c409685d301ea38ca03ec6eb0896105c003801f084e209c93f85b1089203f435040078c5616c40d495a5200250142eb80071c2204dca4490052c4a1ff43a880e700fa268474240e78c5606a480085d7280a04dca4490052c4a1fe482d8427082e16c409687d901ce231209bc5b1266a04da0d4c62b020206a4a02941d200a17f431594050b6216ec2268451088e414c7089619266a3fe4b1e8e85253211e440289651cc2232a0d4c1010c5650142d886eb0c064e5ca0e844d088e414cb0c933505aa58f48358fbb273e2ed207ec0fd1c2d04060808a35035904060d485b10c56569412d81af2012115c99a868281cf0cb407380fd02023c2486a8f5881eb03d419541af8c56005401a41a98c5600540d441ad8c564e5c0d4c44d006a40220d1cd91227e1d3c5b641378dd6569471f86008267090c11e8894824b131c21e93f68247139c23a40d7a7920c043d18663094e035a089c08907c501061db951d00810226044920681f71c6c38240a98152048c92b401b8036003a07bc7212875036e31c9438816b0d9401b407b855e4e4203cc8e70846399203ac0c3075e4b1c1a64073870e1d0a032c38f01f500361ee89ae8007273c032800300a20032032c9cf000601941e0800900a201ec03a807910922134437880f028e1bdc4db86d90a1600d44e2940512d201cc4eb89330226269203cc00300ca0f04004807b00ea01e407b864b136e191c359814710da1ed406d80b481ef03dc4e2813313ae26dc039c00300ca0f0400485b10c4e3884039800300a201ec03c90cf08063f1a039c00300ca0f040048073063a049493f413381ee2714a0289b681ef01ec03c85af0c8e26dc32880b5848a23f203bc64b296501964a880b500ee01944db407780ee03dc001892111c635b44eb40f7816a01dc4a8800300e60d6418a89b711c6275c0928137221249fca9740b592a2000c0c58991001a273a03bc95110da20cc408884701ee04cc4eb84e7136e47e4001818b2bf20414b07899112b6196405a807724d225e412589c5097e0c7a099c9d700cb000c1248241048a01d403c87290cbe12cc31a931100a2019473c40f792a203dc001818b026503de43687b503460a4c07b41a392a221b441981330ca6211c8fc88f100ef000c4c8807300ee01ecb078359062a57e411e92690b8e27142d386eb0d9e068c0058f5683471bac07a8401006504ce43687b5136e091447e80f780ea01e432b80f7054a0e3c1c3889129c222fa07bc07500f20a82006d343249a47e2001c1a312a206a447e88e3035a0bb41c6807500f20a743dd878b240204cc4ef800306d203dc4eb800d015a271207bc90d095e245a001c2ed13be0da40d481a30d120c2407b807b00ea39ec0018fd0826706b41c681a913be03dc0d1807300ee01d403c86e7035e1a2417880db06121ee43f183c707220d7418a8f5306a20d3c09991da835f06b41c689df01ee01d403c81af16660bb414e87bb0f1640cc45641af93be1b9c0d6838d00ea01e41ae83150c6650b446e89c50c1a06bc32d85a929da171a0d7c07500f22344176829d0f6e1ee43d287e304e257ec1e341ad81ee22d20d4c1ad035226920d6c0f7116a068c4a8838d13be01ec03c87230abe1ebc9968969136e273c2ae93d08353238c0d1895101ee22d41c689df0aae48040ff878d0f161f9499389d70e42198c2539191139e25a44c387070c9e21a20b3c565062a065491e8243026a0a1c48d815b2a424c3412a40f793be068c07b909102ce4f1c49f88fd12a21adc03b892107260dcc3e887df293a238a0b3c16700e601dc03a80790aca06a40ca81cd1ca20a1444941a98352091403d80790046254449f89b7139e0e149e841a9897e53ca0b3c1670cc657f20b3c1670132159492792c322e5059e0b38721134a065404c89690352252449b809900ee01e4384838513ae25a42aa92030caa202440690eb10ce1abc1ba41a9939e01ec03a893310122114875865500ee01e4323893f12a21afc92141678382462a07bc7230ad6059c8c580f712fe06a41d240f7855e03da0d4c54324c9059e2528166834f14cc02341a393be068629c80468337053c8504159834236141ae94c30d6206846c29091034236140ac886b0e361c643738315047a1a74a61804d06ba1e141a980f100664c2c1a781f72066066c1bd9172833708f4a61804d0d3a246c4219033062a1b9c1ae878506a603c4019930b069e0ec40fb886b0e3656742a3873f196a178a0acc1a303423614a61804d0dce0d740cd8843062a0c248b5917f06a60d3ca3883912122283c81984bf0046053c381860d1cba05643cb941b1419068e0d087671b0906869e3899103421bccace952e834306840cd886d0f6a068c5958a8717620bb410c41a390ee1f9c0d0819b16562a1c5d88cf3223607fc2528d5c83434f1c1228991108635bc3ae8a87127a348c17f8d7e8337210c65b4189950e1c242c380a31322155c1c4818905ce32dc60193ff09ce360a0c9c3170ec906160c287d3031324f405141858312062c14985bb2c1e4e449398293030a4f1c3054191862a0d64b0890a683131a940c28293030f1adca7087e0830b2644011865b046d054e0a9911a830306040518659132206140c3838f0e19061e0c08a7d0cb2028c2aa87e10b3506160c08a170146264432c855d0b36) (ReplayFast.packedGroup 6 0x29a067c0a7019e092412088e50c7e1442067c02916462b3412280cf070e2aa2067c2450c46010c2c3802316022aa428980cf0ca22cba067c05127f9010e02180090086029c1228249048204a458c80c78036146c04940a780522c8a021c0291646010cafc810504de0044436881106b626441228241020227d404a8b030046031a04ac4af0125010e57080291646010c58c408f8046029c2118016808712bc59982450086039c5954043802221cc1dc89911552089c5974029808609bc0144043801224f4014c6a5019e00a4008886d106626449a1801110da20cc4c8812f19f100a69e38043019e0704008886d10662644368836f268600a4221884e805300a40218991002221b441993430e2a023a014c9910086033c0e0801110da20cc2e385a724d200a4121823d02b21bac04a4043802221bc4c886d100860dbc9e380e101ea196425780230b8a218a07ac0e1019e3332070d3c71322004443688330086033c09780111902295405884af19c102c643a882b0355010e058872900520c041e08663002221b441989910cfa57e41ac80432c720a541eb81c5037605a468992690312312a058c72900520c04331801110da204441989912bf20d640219639020a0a541eb8551038a22c40b480b124d23512067c6a5005208f412193c70dde129c25280a2815727d40a18906814726ec0ec872c811f311452f8de11a4900a60478029176d023e047818b002221b44198991268500a60c2808f031616ecb07805f04960ebc1d680290d31023e3e9808f0b0e061450b87d3011e161c2dd81810146004443b87e710ea20ac0c28b6d0b0e1bbc0e18a3b171a23e410a408f81ea028c0478a3b0a5624b4008886d106626442e5840724a1023e05180ab011e280c0df84a5149d023e05581b701c2285c051801110ee1f9c43987a710da1ed441989910cb627f4997949d23be446c1768275122a0dbc2e382a7053e09c401c80cf011e16b4164875b04ad02ae051801110ee1f9c4368991025a073c0d2815303b6188c05541db8ab62c020d2c0a3034a156c5c641a5825a39ac008886d01c216ec36881a5109d073e648855b16da06fe008886d025a2534618412d8fa6028c00888770fce21b44198991025a24f4648934314be2e1c0a98afa825b1f4c2dd80a306b6428400e811f272222a41c8812d01c2133c0518991002221b441993430b76330c22192d8825b028c4c8801110da20cc9a185bb06de038425394710b8e39543598a1115121cf452040e18d4a2644008886d10664f1c9a187bc81a312bc6bc406f837e0344112835b067a567426e806e81a3076c0df81430dda26440ee80d1285e04b412c80e10a4e077c99240d183ba076c0df81cf0a4e078419c81db037e050c4c8834103ce03442f292fa83cf050c07041e183ce050c4c894ab0f9a54ec07081e083cf0eb46e441cf837e073c494952d0679078602d81df9c0240220eec35b037d076eace81bf839e076c11280a3037d076e06081cf014635540fe81cf03b6028c68d86dd1005076e0518c10839f085c0b540e18a160382056c32d015a36120b3c4e1094e16fa05fc565032a48f443f80bf050a059c1079531076501860d68060839b0ac40e641bb8cc6167a089c365022502ce0dd8121013215c4660866913c2046c9e39271039e3074105817d0b8231cc3ed80b30959076600d80a10545075e6c686051b1503f618e80fc83ab21bc00841c997de287c4328b3c838733845788c7916fd07063298566837f06dc60841bd8e52107a0ddc1fd08f505a6122816925d61f220b4c24502d2010c6728d8082d308f4b07801b0066091442189d306b20a040b4939c836f0cb400440b58bae3044591824f0169038e07187a2836335d43378d78835f35a412f8d6a835b1594334809908e6104c24b41a984764e920b6c6d30cb61f720a3c5df0001009e0138513273504de1fb84d0826336540b68d9a817702ec2c24055802208d2005c1d9058601543ca800a81fb1baca1583a724e65984835835681cf0d6c003401193221bdc01a893d2b3a264437b850b0882004426390988023039c09880110d3a214c97288b68023264437b844101fa142c008892a81cf110407e813701ce264437b850b0cce004405b8157047d04c607e89910dee142c2209099098e04c4289898912dd04c64d3896e81fb264437b81470db21bbc07e959d026e050c19d84dd0cf503f660188f902620614a8b80fc826f050c09b89910dee142c0a386d901c2300a09bc9910dee142c112835f05a502c697580b0825b0c741d8825b26bd039e25789910dee00d449e80e681fb355407ac1851745039e4c886f70a16051c36c8c030286038626292d481630d7c26a404386b21c9a001c0030085026e00181b680fb000c35c4049800617aa00fc0031275002e00180b0800f16c4315807d2c32002cac185d50e3218a438e9335000e264400f94050dd6039c12c812d087e50742fe804901fa03841a080f50d41012621f8049274200cc13f809a81c31c6417b83e51cc203848ae412d84b618ac2d893350b9903f62c982b51f9a3ecc7e88fd91cf611e43208cf681cf18ac2d88007003e1bac190931b087e1a82005c5b10c5601f499a96190dd64edc00583452c6a180a005c5b10c5601f43759619063a418c93f835304b20cac026800a80fb18ac03e8417000e)))) (q (q (ReplayFast.packedGroup 6 0x34ba021c009151d00d60048aee805f0024553402d80122bfa015c0091a5500a60048d8a804f00245de4017836206ba005c0d3001500460a58820801f00bc075801c801b57e43948d9e80130024137800d048a00340078011001200a400b825d048204a4013802b006a00b43ec4035a9c21bd4a0293a1048218ac01180511eda1c641b285f71d0a05cc0828fc102160a6c5c8402b804e003400881290012003c00b8241280a26fc0158f6d0e320fa2015c01b0fb1009e0068011001e00a400b825d006a501401180272b2e33d40774027801a00440078029002e51cc12e8035280a0144379886d004600240138b7901de023c6944017802e009ca708707008600ac5dd838f1519010e00b802716f600a4a708707001a003c008802300a2010ca02825d006a1bdc9fe886d10ea2044415805516fe2e8c5c68a1710822e5a02ac38f12ae295200bc707001a003c00880170c96015412e803480ab00340078051005250140218055004600241e086f727fa21cc43a838707120ee44158b7f11f6026c5d1405580a231845ac8c4b05de144c9d640178e0e005c015c0110052008c028802b2a4601ba015c00d001e16c400880290842189c67a802b2952212c19b402b8046014401a93fc802f003c0088029004600340288241022e00d437b886d1022005c1c38bbb171a10a45cb401798e2312c2148c56801f0044014802300a2005cacb80550056003c2538e4500e900ae02a8017002200a40068043048a52642538061176e00ac5dd4061ab2e5264011805100c231bc1c3806f96f6386a030d499004619440158425070e31c202ac0172b2e004401480230012003402880432762018432f82450e5218d4259958300de01540468651084a0e1c5e58249049e027c7c6829b1cdd02360119597293231bc0288387114101560288bb700462d645bf864f00aa21b436885fb25d2285a037cbb12b2e008c028806f00eb31ac212406f97c22fb2030d59700460144368805510da0dc4427824500a2015443983b9293231ac030802b04e62eda030c0511b1218540c18c70802f0034122801700120044014802300a2010ca70802700aa21b4437808d0e1e0184037830280c35384387805100aa21b4368807500a2015443794e100c1023601186d1011a023e40880230bee1aec60692f880eb2a346b28865177501be5db86d10f862a2a030d4990da200ac5d887c3150d00ae030856c804f009c0064017802200a4011800d00a2010c3688d1300aa21b4439883f001e53840e48017004f37540474017aa360f149cd884f049a178437a4011a78e00240068359000e210cacb95f9020a090412482450052005c008886d1022008c368860b109e2de448180272736135c25c89d30ac60a8c0a280f301e201d44634017801200a40068051048a1ca4120831506b257e40b98635000e00540b79273006a38ac80494c9003649640a780eb111200ac05d811c80130024008886d0052003402886d1048a0924120806f0c921c7432f85d30b9e0ad405181a31fae36b4194884f0232005c011406f80120034122806f0aa2158c0538cf5030e0262053c00d0ac615441228009002221b43da86d116f2028c42785650e0e37040d18bb7043233e2051c00d048a061a037c6ef005201bc2539180811b2dec427406f82d600341208249048a00a4037808d0fc20904122800901320e7473880ea81330914008886d0da2213c4699597011f00b4075408d8232023a037c6ef230100a6252800d048a01bc00684af01ce02540d18029176e2eec0868bb0805301bc0068241005233d4008886d095e1b440468cbf1c6e0f44a65408d895e068c037801119ea21cc1dc80510d2501be2af800d001239dc12482410252031a030c66f09e900a6295858e801f0914006ce91001e00340148061011a2a0a030c06f001e0034014898100a21b440518a83175601843e181d5067d0186006806f001e018404c802901a1028e00680290b2902660148a83004600a44c086d101320044436884f061604ac4d64099804600a44c08051067e02361c78baa80df003c0374061801e00340148061013220640464099861626b407e8842811b00d4014898100a216549fe406f80522062030c00f001a014401a802904da1bc443789810da22a0c6ba8bab1a360e3c328855b10c5003e0068051008600a4541800f00de346c2ad8061006a34fc36d86f110da204445881050a6a3eb400483650036017c112819680c30034021800f011a00a44dc8060811b010c006800f00121cac01489b90bd20d9400d805f048604cc06c9635016a10f410d8d6e80df0034021800f005226e4087400f82ea00a45418d550aae35d402886d11a36144c37b886d011a33ac64e8243145617ec3038c69062e014428986f710e620fc4368811005235d44dc800f06ca17dc08284d724ce12e469f88ef00de04ac6b793c9182206c42f0408d80a200a46aa8d1b0a261bdc0148d5513722a0c377808d016232c2046c9bb0e520d9412181330062028a030c33b2b3900360b58029014e014402180971af24f1c0148c111ada0ba46aa89b313720f040cf826f1a36144c006808d19d500362b280990c4a01840d6823d0019025e04b86a6814f4f1c0de80088087029c02180cf29c201443688e4f165e2aa44fe865110ca0e3c4a2886d0dba004455f40a7848a) (ReplayFast.packedGroup 6 0x4c31a8053002a59a2009c02b01ae00140c8839b012e042c0b9852700361ca400e80d900261b343638319064e25c4474802b01ae129c6808e8b060a0b9483680290246040c01692a30069004e015872901ae064406c801d000a0e6c04b810b104613a4056832b020a047c9c884a71d1601f406f830502ba004c01481230206028c0178139006901f62938211028205941064077895e023a027c365005701f40478099014e014402780290daa00ac040812900ee1f7c046809f264e1294031404f80a21b5403480290e0e00ac040807d01a204740278026814f014403e802b00d21b5401487070102026406e804308fa20dc0538075015e009c12280b502e502be38382f104f20f82053c0990daa034401382f107c209dc36a94dd04f500ae9e3802b006201d2015c09900aa02bc0588023070a0db4073807d0236398c0be86710fa21f7c1e380a70ab200ac0ba802c81630db41db80e700fa159403480b1023601a40598245104502ce1c28709022651ec1fc40af86da0edc073807d00d202bc05980b181fa0c2442c40af8046048403e80fd004e249c01440ad82020014037407d80fa006403a8051015a129c04640ad8052026403e824502e60e14951407d895e009c069809900fa008c0348051013e1b5442787dd0fbe446c0318031015d01f608e8031021901a60b380290ca202b2025d3a10161006606880190abe4e2200cc01901ba031c04c8043048a05cc01485ab0c9a034c06880690d121b4c040829300c2018c4338717106e1f9c3c6804b00aa481c9d280e3013e09dc0be83970732106491489c7079a1274066873b210e163403e404b81320064021824502e600a432680d30da6263402540d18032037412280d10032020406981730da6023c04f80f50c3a492206ec043071a026205ac16f013d026ea7d80b4800b538404d80051086027c02a80bf86ca0022002c005011e001404d80dd0daa034c0c180be81bb030402840bf81fa054c04f8081023a185c924409b862e026c262877681731b54028409b800a020406081731046045c01480d301720474433809b106e181404f40b9862e53ec3748dd5098a1b3c2dc80b58bfe17da04dcb330136536c05a4005895e00a46ea8317000a102c0b985ab021e53ec37480bf023a020421c80dd2836101c30684c512e211042938466800b02fc18b8dd502a602e4002906301d6003c12080f901e61e1c18b841d1252376a05cc0d3017205ca05fcdd5017d029601480d30149037e394866a81bb172441d87e7013e009c04c806322350316a0d80288173020404f802700ca010a058c08b061203f46cc8994815f4f1c07340ad848a009a02cc0070159013ea6d809e8063538400cc19500620ba400c856b062e4e9412181350706056c14284cb0a9207ec10795310e8100c60188195030d00c606280b9032a159401884c50a9a11d418b94fa80631594018872d0e3e06540278549239254dc0e68380809f033c26584cd00b100c62b28195018a02e4067843500621b3406e40318aca013c21a80b1285615342a4941d0d0611d401885b7208602ba058c4c50162152205cc0df0aca06540a9824502e611dc0c3808f005203bc05c828308d215a40a2418780d24e9206fc0c5011902e60b981530b52023c0778b1b0c8502c62c187ca814f029c05882f50069019e14283170172019ca2c87ad047a090c1228669057603141c1848d09261f5c51d872d01be03cc84440df8e5a481cb1a81930f5a0c5c6ea80330996151c2b989c313f214941ed81090b4e42241b494f5020a052c30680df15c2040c65d40df8046037c0c381d11c9e27c43568b0e830f040c6b140df862e0e0c0be80df02062a2c0da81ff105e164206fc1d11c9e1e8437d89fc818b375418b84a901be061c062876f05ae263a0c3c18d112e1e8c4034185848a18ec58d80ef0cfe0d948084183804e195c047405f820a57e42fb853508ba017c1b2926f03ee266a0c0c181156e304c30e8c0a8303060430b8613181d0606599860f1569058e32c816282eb0e1453940058c6a001209cc55d0371044e384886080971bec02583ca817f1ca425988550225020605f8485010102fe021855b00a102060308557008501a60148139048a05cc32686d30e0e12bc1c880d7010201a40714081827224f404080d70cc6375405f812c8273035c6ea80bf095e0e441228174825b1eb409c40818102035c05f84af01ae00a43838391030209140b9812d0da6038a0c0c245147605d606b80290e0e05cc411864d01c7018404c83cb0085035e1b284b306021ca433182952792035c07181c7057502b607794b6801300240564173801235ea0b3c00902cd02ce00480b282df00240eb416b8012162a0b4c0090a59018e004806282a700246c2414f801220f20a2c0090ae904b600485be825700242ee4129801212f208ec009060d046600482f2822f002411c410f801237a2086c00907a9042e004821c8203002471240fd8012164a07ac0091b6d03c60048b7c81df00243ce40e7801255ba070c0092ab5034e00494b481a3002427040cf80122782063c00913b502ee0048516816b002465e40b1801231fa053c00919f5028e00489fa813f002459a409b80122ee204cc0091981023e0048d8c811b002467f4075801231ca037c0091a9d01860048d6680ab002460e40518012)) (q (ReplayFast.packedGroup 6 0x14e428480452015001e002801529ea11ac00583c9000e02a429c84ab0a1a4022003c005002a001c3d88910802b001429c80052b0201341c89207045e4e940798dd5002a1f6431b88b9292a1c1200ac00528823754ac08391274a03cc903822f009a00ccb0b8277062e002c04480150e36007c30686310df219fc46d80710036009c000824f065e357401483c5002e042444e850d1a89005e0029441003e18c41c892072b02585c044867f0036002c13b822f0c1a4e940798dd5062e005437c88db009a01ec4d880330e3604dc072802700020cbc0148017049e39749ce80250012498ca6685a70eba0b82014c001007a052c7854027803a2c8c2fc8b2e8037001400f86310c1a0e44903944104ee006c00e8ab90bf22ad200dc0050722481cb0b8001003e5104318867f0112006c232801f800a0e4400a80252b02481c04494412c2e4e941b687cf20a649ec33f80272c9e015c55f88051fae4044802815d093a007c7bc4027800a0e449d287cf24f6414c90380892882585c0058181113a009c5998b230c1e00146a28d5d0a1a02a457c4027800209a49804025800a5604903822f001651046ea93a501e6013401983172616221c1fd86f908e60d1a00ac0050722481cac0822f20ee0a149d292df0e0a49ec00a401b808a00f200ac465114e05e2005c00524d61194002801b24d618dc07b8025000a20a429086c50a6e002c391855f01aa005421c8619009a4e4490391cd0b3a152200ac0050a421c8c2af80d50446084c041800b10521b8c9d880150e3e19fc15a82af03c5009600288290d8a1484391855f01aa16742a3401d86962caa00dc005001600541db88290d8e49ac31b908b009a1c8c2af871f00f605c415e92630a4203540ae853700120db407b86e3229201049d88587089e116425284fb0b3a000400c801d004a006c7064025807201ac3a387a90fe600947ea8e8305823efa012c039004e0794012849f0f36400a013cf0513263c0a012c0490f3239ea00ece071fee3c047408a3d1ff5006600095790032397c70340198032099c00dce0f029e382200ccfcf029e3f5200ac1a70009004e0a78ff0801740cc0024009ab02052c0a4927b0351001e48286132abd001600380790009001e0048025003600142b084bf000e14bc26f4007800a001c0058027003200940218015010205cc36980dd0012023432c810111061e2c031801303660414ae64013801200142b084bf082a05f4ab5400b804a001c00a80630086002404680050526022c009800b120204c46ca8d9b02be48fa009c293004a001c02180dd010205cc004808d0cb21b4c441880f002603b200ac4af004a005200dc01b003a009a00dc0250526006a012c8250009006e004801a802b0054004801d803a001c00c8007025204640408005004a24f40734025800e04040b986d301ea412200ec007013100560048015004e006e00381730da6010c025808c802b00240788007023a02040b980a50027010c013808d0116001c04c81730da6101c257806300162654176809e801700142b084bf029a04c426f400994760012003c26f000b00ac0048095013e001400a861702a600ac30e8173280a0234004802705de1a24003807500624e84021808b06ca4b0473d4007813e001400a861702a600ac30e81730d12014436a8009004e0bbc00580690e120e1c427885b0d22001c0094015802a027c02886d5000a002401382ef019e00ac00d801d280a18ac2b7808d06ca532404a8daf008601841c780ca803b005402a809f017e00aa00dc00902e6009c005801b0062010c1c780c4803700240b9809f000a009c177801a802b027c0028009004e0bbc015960f002a001c0b9939124e6006e03a80870051001e0158359000a1a2400380ee802b00ac1ac8009000a1a2400a801b000e09044218509051203847e1401b80120014015960f00a21b5404f802700164e44939810100350056015960f06b2027c02886d5000a002401382ef001636a400a939124e6006e0398074802b00ac1ac809f000a002401382ef0d120162009c18f280a0d9400d80930d42138c05b400f81861612005c023094a020401582990045002604f80090056001400595f92c1e091411e810502e6187402880cf011a058c25d80ab00dd002e028824502e6001430e8009011a04bc419885b107220ac40b880f106243ac2ac8145018e015400783130e1200ac03490590712010c17480610d1a1a4c240811508d2127403780290c82159426285470a9a15cc0be859100160dda007c009011a001412281730c3a08f4344802b00d204bc41c8833102e216c00780cf00ea018418b868d022a01bc04d80ee801f00ac002868900be06140b184bb05c601ba004c0b9001100366ea819900ce206a004c009013e010c040802b014201d41c48101000a1a240348867106e09140b7817280130b6c0154005811e013c01580d7001a063c00780050482092444a4005813e023c0278077000a00ac00680d7031e3a2a002c00d000a002402a4005800a00ac394800d01b2472431780010026035c0c7800f012e08841bc9583024603847de8fc104d6153c6fd84530049004e01580d7001a063c0078005004605a40b5801b0d42208c7458391044204ac189889b0051003601580d72bf2033c0078def001a12cc0bf40058056035c002801b0a4e) (q (ReplayFast.packedGroup 6 0x21ac38c853929860444000823d02ae539c46d800910be4b1c7f78feb1fd2003c0094009800a000c3738315000208f4435800d2986044438c80c9002e055c46d94e70a720044004800b06a60d3c0fb814b0b0a16cc00c4001800a000c00a94c3009a00440058009002e001c8b580011aaa32a409e8ba280230014008800d1d22001c000801f1a8a217c29c8fef0a1a348a000c00500060c5437383530002066c9bf4001800a000c18a86e7069e0d4c0fb8001001a00247488017019235140ac90f9224614e4a61814b004200f200ac0150005004600285d70006032433f800d0012005c18a86e7003614e484f87192986004411e81570266539c985802306a60d3c000814b0076099c2d9801c804700142eb8003019219fc0048017000e4b4caba92cf077e3ee47f68ff505ea190465d401d8bae001c7e58fd91f9e217c0a34011800a000c2eb80090036530c02687670dfa4f1c064867f00163a440118017062a1b9c003830922d60d4c000801102961cd401e82ef036236a40b68065148d006e00280031d22001c3b38005019238dc00b8261278e32fc5468d8107950036002800329ea18c4ace4009800a000c18a9263000a00340018e91048a1e8400e801b01922ccc00b800700122c8c3298e4f15c238d41fc400d800a000c3b38005003e000c00b80c90612006c5998e91062a1b9c00594c320ee1bf429c959d045a00241a981491eee3dbc00682f10e69007600d80030016008c2ab85552bfe28ec4f5401b80162c62006cc91193e143456a400995c207fc4fe4003800a03dc002800d00060024054801b0a721ec49c384dd2a3a0ef41db908d061e1a140f99581046217fc0928d45004e0074010c00b02aa0f142868fd3196e0bd46c1400d800a03dc002801f000600846a2800d0012001c012801b015214e47f793f50a1a3f2c64882f51a3d0096002801f0006003400481a1001635640038ca305ea4fd47e54021801a002400f82630002001483894f520fa001c9fa84650109003600f8b2b0007001400485d704c60004003800320fa53d4838800d211a1a14010400d800a000c292907d0dca0024092800d270e13741de83b7157a14140f98231009a22ca006c0050bae000c00694f50012098c00080070043113cae8400d800a41c40048680800700142eb8009004a51043428025001a00242eb82630002001c00580212c2600a48e485852a6e3fd47f683f303a63dcc16785db093a3fa40018ff308aa3812014c0050bae003401280212c2600a493d854f0a961b141984029801a009401085d7000e00a47f78eff09da3fc2014c0050012584c02383bd088a07cc1fe854e804f3c2c80784ed2015008600280470012175c1318001000e002cae8938723920082006c0050bae003429c800500125104340400d801a00242eb82630002001c00591c91fea57442ed844f1fe5003600485d704c60004005800d004a34e401380290bb600ac227900c8057162422790088053402c2c4900e804f00140238009000e00a47fa80271ef500a600280470012175c13180010bb6113c00480071fe63de4013c1ed0779009629c8004801b001400485d704c60004003800b264234e4ae88539000a0004023805d0b120ef40f68f750bbe3dea004c0050016030c01290ad05ba0b940d085390f620edc18b9253212224a4006800f27d60024013846500fd009e002844507fa584c22a80fb0a8d0086000805d264213b47394009800a00940d0800b076e4244494853901860b7418b9253001a4fac004800f02fa560408280a90f6203dc172802108ca1c12010cd4500161c6c01386c50a8e584c0108155078a143465b894b150d009e00284650e05003600281a1076e560408f909101ee002c3728731098a024438c917f001a04b2012c005000e002c00d802512523dcc01392072b0208bc14285390f6241dc7f78e1f0051009e00280070036002c01289291ee6030c05e80f70a721ec47f780290dca1cc426280270e36049c0bd82530a9a390c23988f68053030c003800b001e3fc42c48d3909da13ac77f8feb24f65884b09854e804f001423294f4804b001405e80070016046c93185650d9a1b1c365831b004a3fc400794f50a52009c22a845f12e2016c20281510a86072a013c0050016003c3988721000e14a47f794f502363ae40cf817709fa3fac22c8e431fd211dc2f8809d0dbd009600292630d961b1c3668565000e15cc2a3854901fe3fa43d8800702363ae401f819f004a49ecb098eff01d2041c85c8feb0eea4da2012c005000e046c75c819f09d214a47f784d30be2058405d401f8f62001200dc1a10009001e00281a1000d005e35a8004800f00143d88005000e0c541c886e706a2002c1a792d3240e050c9e3813f02760674435871b045a4b1ca6180bd001e17fc985854a802b1d9c0024007802a557c0038017000a036c12286370f620c249d88804802f001400a80a90956001c06d955f00160f241228e1f0c6e005c29c830908d64ec4286800100da402200bc0050dc618a438c87fe800f001400a89052abe002c003860d0c6218e4488801708d603040118037049e1b4c5e58bd71836006c38483850ca6492200bc005002a001c31889110c72557c00583c9015214e4255850d2762000412780171fa6006e5eb82f51835005e00280151222557c9d88001049e) (ReplayFast.packedGroup 0 0x506d200143d8800500220034001801701920c5437380070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33953 : (runProg 6 (evenMask 217) (s33953,get4 s33953 0) p33953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h82 h84 h90 h94 h100 h103 h104 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s33953 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R Z7752 u28 28),(R u1 Z4 1)⟩,⟨(R Z779 u12 12),Z4923,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),Z5488,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z6826,Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3875,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,Z5044,Z1046,Z1046⟩,⟨(R Z1945 u40 40),(R (R Z5607 u63 63) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z6993 u28 28),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4316,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1223,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1223,Z1223⟩,⟨Z2236,Z5755,Z2236,Z2236⟩,⟨(R Z3120 u122 122),(R Z7249 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z605,Z4582,Z605,Z605⟩,⟨(R (R Z1497 u94 94) u125 125),Z5268,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u109 Z2431 109),Z5866,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3443,Z7483,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z801 76),Z4959,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u100 Z1750 100),Z5511,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2684,Z6884,Z2684,Z2684⟩⟩,⟨⟨Z297,Z4084,Z297,Z297⟩,⟨(R Z1099 u18 18),(R Z5068 u84 84),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u7 Z1996 7),Z5632,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u104 Z2916 104),(R Z7072 u28 28),(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4367 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1277 121),(R Z5181 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2274,Z5781,Z2274,Z2274⟩,⟨(R u126 Z3301 126),Z7274,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z653,Z4668,Z653,Z653⟩,⟨(R Z1577 u63 63),Z5296,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u104 Z2498 104),(R Z6409 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3506,(R Z7594 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z4987 u117 117),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u100 Z1799 100),Z5544,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2735,Z6905,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z328 71),(R Z4136 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z5102 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R (R Z5652 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2948 57),Z7179,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4420 u63 63) u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1378,Z5216,Z1378,Z1378⟩,⟨(R u109 Z2334 109),Z5808,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3337,(R Z7322 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z687,Z4704,Z687,Z687⟩,⟨Z1606,Z5420,Z1606,Z1606⟩,⟨Z2566,Z6737,Z2566,Z2566⟩,⟨Z3547,(R Z7650 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u84 84),Z5018,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z5571 u63 63) u127 127),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u126 Z2812 126),Z6944,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2185 u122 122),(R (R Z5737 u63 63) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3034 57),Z7225,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4544,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1427,Z5240,Z1427,Z1427⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z5848 u117 117),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3385,Z7412,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4732 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1653 u94 94),Z5459,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2635,Z6776,Z2635,Z2635⟩,⟨Z3616,Z7717,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R Z7764 u28 28),(R u1 Z12 1)⟩,⟨(R Z784 u12 12),Z4928,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1729,(R (R Z5493 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2664,(R Z6841 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z263,Z3879,Z263,Z263⟩,⟨Z1070,(R Z5051 u117 117),Z1070,Z1070⟩,⟨(R u104 Z1952 104),Z5612,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2878,Z7005,Z2878,Z2878⟩⟩,⟨⟨(R Z462 u12 12),Z4332,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1230 u84 84),(R Z5162 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2240,Z5768,Z2240,Z2240⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7255 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4588 u63 63) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u62 Z1510 62),Z5274,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2461,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2461,Z2461⟩,⟨Z3452,Z7569,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,Z4969,Z811,Z811⟩,⟨Z1755,Z5516,Z1755,Z1755⟩,⟨Z2694,Z6889,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z306 7),Z4102,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u82 Z1103 82),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R (R Z5637 u63 63) u127 127),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u104 Z2923 104),Z7096,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u90 Z485 90),Z4384,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5185 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u76 Z2278 76),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3305 126),Z7287,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z663,Z4676,Z663,Z663⟩,⟨Z1581,Z5301,Z1581,Z1581⟩,⟨(R u57 Z2509 57),(R Z6495 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3517,Z7599,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3805,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u90 (R u82 Z910 82) 90),Z5002,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u100 Z1846 100),Z5549,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2772,Z6910,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z335 7),(R Z4152 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R (R Z5111 u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z5714,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),Z7190,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4459,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1386,Z5224,Z1386,Z1386⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R (R Z5813 u63 63) u117 117) u127 127),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3352,Z7326,Z3352,Z3352⟩⟩,⟨⟨(R Z699 u94 94),(R Z4712 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5428,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2585 u18 18),Z6748,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3574,Z7687,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3854,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z977,Z5023,Z977,Z977⟩,⟨Z1871,(R (R Z5576 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u126 Z2818 126),Z6962,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4200,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R Z5142 u84 84),Z1182,Z1182⟩,⟨Z2189,Z5741,Z2189,Z2189⟩,⟨(R u121 Z3058 121),Z7231,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4551 u63 63) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5244,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u126 Z2388 126),(R Z5853 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3412,Z7421,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z733 71),(R Z4908 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1658 u94 94),Z5466,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2645,Z6789,Z2645,Z2645⟩,⟨Z3620,(R Z7733 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R Z7768 u28 28),(R u1 Z16 1)⟩,⟨(R u76 Z790 76),(R Z4933 u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1738 u36 36),(R (R Z5498 u63 63) u127 127),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2668,(R Z6846 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z270,(R Z4051 u84 84),Z270,Z270⟩,⟨(R Z1075 u117 117),(R Z5058 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 Z1963 104),(R (R Z5616 u63 63) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z2902 u40 40) u64 64),Z7044,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4348,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1234 u84 84),(R Z5173 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2248,Z5772,Z2248,Z2248⟩,⟨(R u62 Z3191 62),Z7261,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z631,Z4610,Z631,Z631⟩,⟨Z1553,(R Z5281 u117 117),Z1553,Z1553⟩,⟨(R (R Z2478 u40 40) u64 64),Z6029,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3470,(R Z7578 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 (R u65 Z845 65) 82),Z4977,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1779,(R (R Z5520 u63 63) u127 127),Z1779,Z1779⟩,⟨(R u100 Z2700 100),Z6893,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z317 7),Z4116,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1112,(R Z5093 u84 84),Z1112,Z1112⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5642 u63 63) u127 127),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u57 Z2938 57),Z7105,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4400,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5190 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2284 76),Z5796,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3318,Z7292,Z3318,Z3318⟩⟩,⟨⟨Z669,Z4688,Z669,Z669⟩,⟨Z1590,(R (R Z5306 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u121 Z2535 121),Z6713,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,Z7628,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3821,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z938,(R Z5008 u117 117),Z938,Z938⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5555 u117 117),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u62 Z2781 62),Z6920,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4167 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R Z5117 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2147,Z5719,Z2147,Z2147⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7194,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4467 u63 63) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1390,Z5230,Z1390,Z1390⟩,⟨Z2348,(R Z5839 u117 117),Z2348,Z2348⟩,⟨Z3359,(R Z7333 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1638,Z5434,Z1638,Z1638⟩,⟨(R u82 Z2602 82),Z6755,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3591,(R Z7691 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3861,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z992 u18 18) u28 28),(R (R Z5028 u63 63) u127 127),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R Z1897 u45 45),(R (R Z5585 u63 63) u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2828,Z6971,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z415 65),(R Z4239 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1197,Z1197⟩,⟨Z2207,Z5745,Z2207,Z2207⟩,⟨(R Z3092 u64 64),Z7239,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4564,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1469,Z5259,Z1469,Z1469⟩,⟨(R u126 Z2394 126),(R Z5857 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3420,Z7442,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z742 71),(R Z4914 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5470,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2649,(R Z6808 u28 28),Z2649,Z2649⟩,⟨Z3641,(R Z7738 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,Z7791,(R u65 Z20 65)⟩,⟨(R u76 Z797 76),Z4952,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1743,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1743,Z1743⟩,⟨Z2675,Z6852,Z2675,Z2675⟩⟩,⟨⟨Z293,Z4068,Z293,Z293⟩,⟨Z1080,(R Z5063 u84 84),Z1080,Z1080⟩,⟨(R u7 Z1990 7),(R Z5621 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2911,Z7056,Z2911,Z2911⟩⟩,⟨⟨(R u90 Z476 90),Z4360,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2267 u12 12) u36 36),Z5777,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u126 Z3201 126),Z7265,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4620 u63 63) u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1559,Z5292,Z1559,Z1559⟩,⟨Z2487,Z6059,Z2487,Z2487⟩,⟨Z3500,(R Z7589 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),Z4982,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u36 36),Z5537,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u100 Z2709 100),Z6898,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4122 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u82 Z1121 82),(R (R Z5098 u84 84) u117 117),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2083,(R Z5647 u117 117),Z2083,Z2083⟩,⟨(R u57 Z2942 57),(R Z7128 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z520 76),Z4412,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1372,Z5209,Z1372,Z1372⟩,⟨(R u100 (R u76 Z2288 76) 100),(R (R Z5801 u63 63) u127 127),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3326,Z7300,Z3326,Z3326⟩⟩,⟨⟨Z678,(R (R Z4692 u63 63) u127 127),Z678,Z678⟩,⟨(R Z1602 u127 127),Z5310,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2548 121),Z6725,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3531,(R Z7643 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z5014,Z958,Z958⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5566,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u62 Z2789 62),Z6925,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4176 u84 84) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z5122 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2161,Z5732,Z2161,Z2161⟩,⟨(R u57 Z3020 57),Z7200,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4534,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u90 Z1421 90),(R (R Z5234 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2365 62),Z5844,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3376,(R Z7360 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4728 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1649,Z5454,Z1649,Z1649⟩,⟨Z2619,Z6761,Z2619,Z2619⟩,⟨Z3611,(R Z7696 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,Z5039,Z1032,Z1032⟩,⟨Z1931,Z5603,Z1931,Z1931⟩,⟨(R Z2849 u63 63),Z6980,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4248,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1205,(R Z5152 u84 84),Z1205,Z1205⟩,⟨Z2228,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2228,Z2228⟩,⟨Z3102,Z7245,Z3102,Z3102⟩⟩,⟨⟨(R u76 Z597 76),(R Z4575 u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1485,(R Z5264 u117 117),Z1485,Z1485⟩,⟨(R (R Z2425 u45 45) u63 63),(R (R Z5861 u63 63) u127 127),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3427,(R Z7451 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),(R Z4918 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),Z5475,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,Z6818,Z2656,Z2656⟩,⟨Z3647,(R Z7746 u28 28),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R Z7753 u28 28),(R u1 Z5 1)⟩,⟨(R Z780 u12 12),Z4924,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),Z5489,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2661,(R Z6829 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3876,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,(R (R Z5046 u63 63) u127 127),Z1049,Z1049⟩,⟨(R Z1948 u40 40),Z5608,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z6998 u28 28),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z436,Z4320,Z436,Z436⟩,⟨Z1224,(R Z5158 u84 84),Z1224,Z1224⟩,⟨Z2237,(R Z5757 u117 117),Z2237,Z2237⟩,⟨(R Z3121 u122 122),(R Z7250 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z620,Z4584,Z620,Z620⟩,⟨(R (R Z1498 u94 94) u125 125),Z5270,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2440 109),(R (R Z5867 u63 63) u127 127),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3445,Z7484,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z802 76),Z4960,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1752 100),Z5512,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2689 u36 36),Z6885,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z298,Z4086,Z298,Z298⟩,⟨Z1100,(R (R Z5069 u84 84) u117 117),Z1100,Z1100⟩,⟨(R u7 Z1997 7),Z5633,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u104 Z2920 104),Z7073,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4368 u63 63) u127 127),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u121 Z1279 121),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2275 76),(R (R Z5782 u63 63) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3302 126),Z7276,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z654,(R (R Z4670 u63 63) u127 127),Z654,Z654⟩,⟨(R Z1578 u63 63),(R (R Z5297 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u104 Z2500 104),(R Z6411 u28 28),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3508,(R Z7595 u28 28),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4988,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1805,Z5545,Z1805,Z1805⟩,⟨Z2740,Z6906,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z330 71),(R Z4140 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R Z5105 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z5710,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),Z7185,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4430,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1379,Z5219,Z1379,Z1379⟩,⟨(R u109 Z2336 109),Z5809,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3339,Z7323,Z3339,Z3339⟩⟩,⟨⟨Z689,(R (R Z4706 u63 63) u127 127),Z689,Z689⟩,⟨Z1614,Z5421,Z1614,Z1614⟩,⟨Z2572,Z6742,Z2572,Z2572⟩,⟨Z3548,(R Z7651 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨(R Z968 u84 84),Z5019,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5573 u117 117),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u126 Z2813 126),Z6959,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1174 71),(R Z5138 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2186 u122 122),Z5738,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3046 121),Z7227,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4546,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1430 76),Z5241,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3386,(R Z7413 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),(R Z4904 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1654 u94 94),Z5461,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2637,Z6780,Z2637,Z2637⟩,⟨Z3617,Z7727,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3672,(R Z7765 u28 28),(R u1 Z13 1)⟩,⟨(R u76 Z785 76),Z4930,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1730,Z5494,Z1730,Z1730⟩,⟨Z2665,(R Z6842 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨(R Z1072 u117 117),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1953 104),(R Z5613 u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2885,Z7036,Z2885,Z2885⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4334,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1231 u84 84),(R Z5163 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2242,Z5769,Z2242,Z2242⟩,⟨(R u62 Z3181 62),(R Z7256 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z626,Z4594,Z626,Z626⟩,⟨(R u62 Z1515 62),Z5275,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2467,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2467,Z2467⟩,⟨Z3456,Z7571,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),Z4972,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z5517 u117 117),Z1758,Z1758⟩,⟨(R u100 Z2695 100),Z6890,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z308 7),Z4110,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,(R Z5088 u84 84),Z1105,Z1105⟩,⟨(R u104 Z2070 104),Z5638,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2924 104),(R Z7097 u28 28),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u90 Z486 90),Z4386,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5186 u63 63) u84 84) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u100 Z2279 100),Z5786,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3306 126),Z7288,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z664,(R Z4680 u117 117),Z664,Z664⟩,⟨Z1582,(R (R Z5302 u63 63) u127 127),Z1582,Z1582⟩,⟨(R u57 Z2512 57),Z6497,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,Z7601,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u82 Z913 82) u84 84),Z5003,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u100 Z1848 100),(R (R Z5550 u63 63) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u62 Z2774 62),Z6915,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4154 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R Z5112 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5715,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2962 121),Z7191,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4460,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1387,Z5225,Z1387,Z1387⟩,⟨(R (R u109 Z2345 109) u125 125),Z5814,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3353,Z7330,Z3353,Z3353⟩⟩,⟨⟨(R Z701 u94 94),(R Z4716 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1630 u64 64),(R (R Z5430 u63 63) u127 127),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2586 u18 18),Z6752,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3575,(R Z7688 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3858,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z980,Z5024,Z980,Z980⟩,⟨Z1874,(R (R Z5580 u63 63) u127 127),Z1874,Z1874⟩,⟨(R Z2821 u117 117),Z6964,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4201,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1187,(R (R Z5144 u84 84) u117 117),Z1187,Z1187⟩,⟨Z2194,(R (R Z5742 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u121 Z3059 121),Z7236,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4552 u63 63) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u76 Z1439 76),Z5245,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2390 126),Z5854,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3413,Z7423,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z736 71),(R Z4910 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z5467,Z1659,Z1659⟩,⟨Z2646,Z6791,Z2646,Z2646⟩,⟨Z3632,(R Z7734 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,Z7772,(R u1 Z17 1)⟩,⟨(R u76 Z791 76),Z4934,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1739 100),Z5500,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2670,(R Z6847 u28 28),Z2670,Z2670⟩⟩,⟨⟨Z287,Z4056,Z287,Z287⟩,⟨Z1076,(R Z5059 u84 84),Z1076,Z1076⟩,⟨(R u104 Z1965 104),Z5618,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2904 u40 40) u64 64),Z7045,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z4352,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1248 57),(R (R Z5174 u84 84) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,(R (R Z5773 u63 63) u127 127),Z2254,Z2254⟩,⟨(R u62 Z3192 62),Z7262,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u109 Z632 109),Z4612,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1554,Z5282,Z1554,Z1554⟩,⟨(R (R Z2480 u40 40) u64 64),Z6031,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3471,Z7584,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R Z4978 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1787 u36 36),Z5532,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2703,Z6894,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4118 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u82 Z1114 82),(R Z5095 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5643 u117 117),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u57 Z2939 57),Z7107,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4404,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1364 u28 28),(R (R (R Z5191 u63 63) u84 84) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u100 Z2285 100),Z5797,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3319,Z7295,Z3319,Z3319⟩⟩,⟨⟨Z675,(R (R Z4689 u63 63) u127 127),Z675,Z675⟩,⟨Z1591,(R Z5307 u117 117),Z1591,Z1591⟩,⟨(R u121 Z2541 121),Z6714,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3527,(R Z7633 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3822,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,Z5009,Z940,Z940⟩,⟨(R u100 Z1853 100),Z5556,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u62 Z2783 62),Z6921,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4168 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5118 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,(R Z5721 u117 117),Z2151,Z2151⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7195,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4468 u63 63) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1391,(R Z5231 u117 117),Z1391,Z1391⟩,⟨(R u62 Z2360 62),Z5840,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3372,(R Z7343 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z705,Z4724,Z705,Z705⟩,⟨Z1640,Z5436,Z1640,Z1640⟩,⟨(R u82 Z2605 82),Z6756,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3596,(R Z7693 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z194,Z3862,Z194,Z194⟩,⟨(R (R Z994 u18 18) u28 28),Z5036,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u109 Z1902 109),(R (R Z5586 u63 63) u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2829,(R Z6972 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z418 65),(R Z4240 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1199,(R Z5148 u84 84),Z1199,Z1199⟩,⟨Z2222,(R (R Z5746 u63 63) u127 127),Z2222,Z2222⟩,⟨(R (R Z3093 u28 28) u64 64),Z7240,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4566,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1470,Z5261,Z1470,Z1470⟩,⟨Z2401,(R Z5858 u117 117),Z2401,Z2401⟩,⟨Z3422,(R Z7444 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),(R Z4915 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),Z5471,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,Z6811,Z2651,Z2651⟩,⟨Z3642,(R Z7739 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,Z7793,(R u65 Z21 65)⟩,⟨Z798,Z4953,Z798,Z798⟩,⟨Z1744,(R (R Z5507 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2677,Z6853,Z2677,Z2677⟩⟩,⟨⟨Z294,Z4072,Z294,Z294⟩,⟨Z1084,(R Z5064 u84 84),Z1084,Z1084⟩,⟨(R u7 Z1992 7),Z5622,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u104 Z2912 104),(R Z7058 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4362,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5178 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u100 Z2270 100),(R (R Z5778 u63 63) u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3202 126),Z7268,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4660 u117 117),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1564,Z5293,Z1564,Z1564⟩,⟨(R u104 Z2488 104),(R Z6063 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3501,(R Z7590 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z4984,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R Z5538 u117 117),Z1791,Z1791⟩,⟨(R Z2714 u84 84),Z6899,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4124 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u94 94),(R Z5099 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2943 57),Z7172,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4416,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1373,Z5211,Z1373,Z1373⟩,⟨(R u109 Z2322 109),Z5804,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,Z7305,Z3328,Z3328⟩⟩,⟨⟨Z679,(R Z4696 u117 117),Z679,Z679⟩,⟨(R Z1603 u127 127),(R (R Z5311 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2560,Z6728,Z2560,Z2560⟩,⟨Z3533,(R Z7646 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,Z5015,Z961,Z961⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5568 u117 117),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u62 Z2790 62),(R Z6936 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4178 u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1167 71),(R (R Z5123 u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2162,(R Z5734 u117 117),Z2162,Z2162⟩,⟨(R u57 Z3021 57),Z7201,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4539 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5236,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u62 Z2367 62),Z5845,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3378,(R Z7361 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4729 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1650,Z5455,Z1650,Z1650⟩,⟨Z2620,Z6763,Z2620,Z2620⟩,⟨Z3613,Z7701,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1038,Z5040,Z1038,Z1038⟩,⟨Z1934,(R Z5604 u117 117),Z1934,Z1934⟩,⟨(R Z2850 u63 63),(R Z6982 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4249 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1207,(R (R Z5153 u84 84) u117 117),Z1207,Z1207⟩,⟨Z2232,Z5750,Z2232,Z2232⟩,⟨Z3105,Z7246,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z598 76),(R Z4576 u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1487,Z5265,Z1487,Z1487⟩,⟨(R Z2426 u63 63),(R (R Z5862 u63 63) u127 127),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3428,(R Z7452 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z751 71),(R Z4919 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),Z5478,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,(R Z6819 u28 28),Z2657,Z2657⟩,⟨Z3649,(R Z7747 u28 28),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,(R Z7757 u28 28),(R u1 Z6 1)⟩,⟨(R Z781 u12 12),Z4926,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1706,Z5491,Z1706,Z1706⟩,⟨Z2662,(R Z6839 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z247,Z3877,Z247,Z247⟩,⟨Z1051,Z5048,Z1051,Z1051⟩,⟨(R Z1950 u40 40),Z5610,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6999 u28 28),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z440,Z4328,Z440,Z440⟩,⟨Z1228,(R Z5159 u84 84),Z1228,Z1228⟩,⟨Z2238,Z5758,Z2238,Z2238⟩,⟨(R Z3123 u122 122),(R Z7253 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4586 u63 63) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u62 Z1504 62),Z5272,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2452 u103 103) u127 127),(R (R Z5868 u63 63) u127 127),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3446,Z7488,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z803 76),(R (R Z4965 u63 63) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u100 Z1753 100),Z5514,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2692 u36 36),Z6886,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u7 Z304 7),Z4096,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1101 u18 18),(R Z5070 u84 84),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z5634 u117 117),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u104 Z2921 104),Z7075,(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨(R u90 Z483 90),Z4372,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u121 Z1280 121),(R (R Z5183 u84 84) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2276 100),(R Z5783 u117 117),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3303 126),Z7277,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z656,(R (R Z4671 u63 63) u127 127),Z656,Z656⟩,⟨(R Z1579 u63 63),(R Z5299 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2503,(R Z6453 u28 28),Z2503,Z2503⟩,⟨Z3510,(R Z7596 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3801,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u90 (R u82 Z908 82) 90),Z4989,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R Z1817 u103 103),(R Z5547 u117 117),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2741,Z6908,Z2741,Z2741⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4146 u84 84),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u7 Z1139 7),(R Z5106 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5711,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2956 121),Z7186,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z535,Z4434,Z535,Z535⟩,⟨Z1384,(R (R Z5221 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u109 Z2339 109),(R (R Z5810 u63 63) u127 127),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3341,Z7324,Z3341,Z3341⟩⟩,⟨⟨Z691,(R (R Z4707 u63 63) u127 127),Z691,Z691⟩,⟨Z1620,Z5424,Z1620,Z1620⟩,⟨Z2581,Z6745,Z2581,Z2581⟩,⟨Z3550,Z7672,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3835,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z969,(R (R Z5020 u63 63) u127 127),Z969,Z969⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5574,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u126 Z2815 126),Z6960,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1175 71),(R Z5139 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2187 u122 122),(R Z5739 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3047 121),(R Z7228 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4548,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5242,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R Z5851 u63 63) u127 127),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3388,Z7417,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),(R Z4906 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1655 u94 94),(R (R Z5463 u63 63) u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2642,Z6782,Z2642,Z2642⟩,⟨Z3618,Z7728,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R Z7766 u28 28),(R u1 Z14 1)⟩,⟨Z787,Z4931,Z787,Z787⟩,⟨(R Z1734 u36 36),(R Z5495 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2666,(R Z6844 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z268,Z3898,Z268,Z268⟩,⟨(R Z1073 u117 117),(R (R Z5055 u63 63) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 Z1954 104),Z5614,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2899 u40 40) u64 64),Z7038,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4343,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1232,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1232,Z1232⟩,⟨Z2243,(R Z5770 u117 117),Z2243,Z2243⟩,⟨(R u62 Z3182 62),Z7257,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z628,Z4602,Z628,Z628⟩,⟨(R u62 Z1516 62),(R (R Z5276 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z5872 u63 63) u127 127),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3458,Z7576,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4973,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1763,Z5518,Z1763,Z1763⟩,⟨Z2697,(R Z6891 u28 28),Z2697,Z2697⟩⟩,⟨⟨(R u7 Z315 7),Z4111,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u82 Z1108 82),(R Z5091 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u104 Z2072 104),(R Z5639 u117 117),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2926,Z7100,Z2926,Z2926⟩⟩,⟨⟨Z493,Z4388,Z493,Z493⟩,⟨Z1341,(R (R Z5187 u84 84) u117 117),Z1341,Z1341⟩,⟨(R u76 Z2281 76),(R (R Z5787 u63 63) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3315 u127 127),Z7289,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z666,Z4682,Z666,Z666⟩,⟨Z1584,(R Z5303 u117 117),Z1584,Z1584⟩,⟨(R u57 Z2516 57),Z6527,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3521,Z7603,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3808,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z917,Z5005,Z917,Z917⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5552,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u62 Z2777 62),Z6916,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4156 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5716 u63 63) u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2963 121),(R Z7192 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4464,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1388,Z5228,Z1388,Z1388⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z5815 u63 63) u127 127),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3355,Z7331,Z3355,Z3355⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5432,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u82 Z2596 82),Z6753,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3579,(R Z7689 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3859,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z989,Z5026,Z989,Z989⟩,⟨(R Z1893 u45 45),(R Z5581 u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2825,Z6965,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),Z4203,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1193,(R Z5145 u84 84),Z1193,Z1193⟩,⟨Z2196,(R Z5743 u117 117),Z2196,Z2196⟩,⟨(R u121 Z3060 121),Z7237,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4554,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1447,(R (R Z5246 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u126 Z2391 126),Z5855,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3415,(R Z7424 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z739 71),(R Z4911 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),Z5468,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,Z6806,Z2647,Z2647⟩,⟨Z3633,(R Z7735 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,Z7778,(R u1 Z18 1)⟩,⟨(R u76 Z795 76),Z4935,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1740 100),(R (R Z5502 u63 63) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2671,Z6849,Z2671,Z2671⟩⟩,⟨⟨Z290,Z4062,Z290,Z290⟩,⟨Z1078,(R Z5060 u84 84),Z1078,Z1078⟩,⟨(R u104 Z1966 104),Z5619,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2907 104),Z7046,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4356 u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5175 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5775 u117 117),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u62 Z3193 62),Z7263,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u109 Z635 109),Z4614,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1555,Z5283,Z1555,Z1555⟩,⟨(R u104 Z2482 104),Z6043,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3472,Z7587,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z4980,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1788 u36 36),Z5535,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2704 100),Z6895,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4119 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u82 Z1115 82),(R Z5096 u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u104 Z2076 104),Z5644,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2940 57),Z7114,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4408 u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1369,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1369,Z1369⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z5798 u117 117),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3322,(R Z7297 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z676,(R (R Z4690 u63 63) u127 127),Z676,Z676⟩,⟨Z1600,(R Z5308 u117 117),Z1600,Z1600⟩,⟨(R u121 Z2542 121),Z6718,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3528,Z7634,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,(R (R Z5011 u63 63) u127 127),Z942,Z942⟩,⟨(R u100 Z1854 100),Z5557,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u62 Z2786 62),(R Z6922 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4170 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R Z5120 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2157,Z5722,Z2157,Z2157⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7198,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z579 76),Z4514,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1392,Z5232,Z1392,Z1392⟩,⟨(R u62 Z2362 62),(R (R Z5842 u63 63) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3373,(R Z7353 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4726 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,Z5437,Z1641,Z1641⟩,⟨(R Z2607 u122 122),Z6757,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3606,(R Z7694 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3863,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z996 u18 18) u28 28),Z5037,(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R (R Z1920 u103 103) u117 117),Z5598,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R Z2847 u63 63),Z6976,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4242,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1200,(R Z5150 u84 84),Z1200,Z1200⟩,⟨Z2224,(R Z5747 u117 117),Z2224,Z2224⟩,⟨(R (R Z3094 u28 28) u64 64),Z7241,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),Z4570,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1472,Z5262,Z1472,Z1472⟩,⟨Z2408,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2408,Z2408⟩,⟨Z3424,(R Z7446 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z746 71),(R Z4916 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R (R Z5472 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z6812,Z2652,Z2652⟩,⟨Z3644,(R Z7740 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,Z7796,(R u65 Z23 65)⟩,⟨Z799,Z4955,Z799,Z799⟩,⟨Z1746,(R (R Z5508 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2679,Z6868,Z2679,Z2679⟩⟩,⟨⟨Z295,Z4080,Z295,Z295⟩,⟨(R Z1097 u18 18),(R Z5066 u84 84),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u7 Z1993 7),Z5623,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2913,Z7059,Z2913,Z2913⟩⟩,⟨⟨(R u76 Z479 76),Z4364,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1274 121),(R (R Z5179 u84 84) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u76 Z2272 76),(R Z5779 u117 117),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3207 126),Z7270,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z646,Z4663,Z646,Z646⟩,⟨Z1565,(R Z5294 u117 117),Z1565,Z1565⟩,⟨(R u104 Z2489 104),Z6095,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3503,(R Z7591 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 (R u82 Z895 82) 90),Z4985,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u100 Z1793 100),(R (R Z5541 u63 63) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2726,Z6900,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z325 71),(R Z4132 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,(R Z5100 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z5650,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2945 57),Z7173,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4418 u63 63) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1375,Z5212,Z1375,Z1375⟩,⟨(R u109 Z2323 109),Z5805,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,Z7320,Z3333,Z3333⟩⟩,⟨⟨Z680,Z4700,Z680,Z680⟩,⟨(R Z1604 u127 127),(R (R Z5312 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2561,Z6729,Z2561,Z2561⟩,⟨Z3534,(R Z7648 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3828,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z964 u84 84),Z5016,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1858 100),Z5569,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u62 Z2792 62),Z6937,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4180 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R Z5124 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2169,Z5735,Z2169,Z2169⟩,⟨(R u57 Z3022 57),(R Z7217 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4540 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u90 Z1424 90),Z5237,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2368 62),(R (R Z5846 u63 63) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3382,Z7367,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4730 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1651,Z5457,Z1651,Z1651⟩,⟨Z2623,Z6770,Z2623,Z2623⟩,⟨Z3614,Z7714,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3873,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1041,(R (R Z5041 u63 63) u127 127),Z1041,Z1041⟩,⟨Z1942,Z5605,Z1942,Z1942⟩,⟨Z2858,Z6990,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4251 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,(R Z5154 u84 84),Z1212,Z1212⟩,⟨Z2233,(R (R Z5751 u63 63) u127 127),Z2233,Z2233⟩,⟨(R Z3118 u122 122),Z7247,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z599,Z4578,Z599,Z599⟩,⟨(R (R Z1495 u94 94) u125 125),Z5266,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2427 u45 45) u63 63),(R Z5863 u117 117),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3430,Z7470,Z3430,Z3430⟩⟩,⟨⟨Z758,(R (R (R Z4920 u63 63) u84 84) u127 127),Z758,Z758⟩,⟨(R u65 Z1700 65),Z5479,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z6821,Z2658,Z2658⟩,⟨Z3651,(R Z7750 u28 28),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R Z7763 u28 28),(R u1 Z7 1)⟩,⟨(R Z783 u12 12),Z4927,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1712,Z5492,Z1712,Z1712⟩,⟨Z2663,(R Z6840 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z261,Z3878,Z261,Z261⟩,⟨Z1054,(R (R Z5050 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u104 Z1951 104),Z5611,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z7000 u28 28),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4330,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1229 u84 84),(R Z5160 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2239,(R (R Z5760 u63 63) u127 127),Z2239,Z2239⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7254 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4587 u63 63) u127 127),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u62 Z1509 62),(R Z5273 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2454,(R Z5869 u117 117),Z2454,Z2454⟩,⟨Z3447,(R Z7568 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,Z4966,Z808,Z808⟩,⟨(R u100 Z1754 100),Z5515,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2693,Z6888,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z305 7),Z4098,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1102 u18 18),(R Z5071 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5635,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z2922,Z7095,Z2922,Z2922⟩⟩,⟨⟨Z484,Z4382,Z484,Z484⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5184 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z5784 u117 117),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u126 Z3304 126),Z7281,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z657,(R (R Z4672 u63 63) u127 127),Z657,Z657⟩,⟨Z1580,Z5300,Z1580,Z1580⟩,⟨Z2507,(R Z6493 u28 28),Z2507,Z2507⟩,⟨Z3512,Z7598,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z909 82),(R (R Z4990 u63 63) u127 127),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5548,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2744,Z6909,Z2744,Z2744⟩⟩,⟨⟨Z334,(R Z4150 u84 84),Z334,Z334⟩,⟨(R u7 Z1141 7),(R Z5108 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),(R Z5713 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2957 121),Z7187,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z545,(R Z4456 u117 117),Z545,Z545⟩,⟨Z1385,Z5222,Z1385,Z1385⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z5811 u117 117),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3351,Z7325,Z3351,Z3351⟩⟩,⟨⟨Z693,(R (R Z4708 u63 63) u127 127),Z693,Z693⟩,⟨(R (R Z1628 u28 28) u64 64),Z5425,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2582 u18 18),Z6746,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3572,Z7676,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3840,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z976,Z5022,Z976,Z976⟩,⟨(R u100 Z1868 100),Z5575,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u126 Z2816 126),(R Z6961 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z387,Z4196,Z387,Z387⟩,⟨Z1177,(R Z5141 u84 84),Z1177,Z1177⟩,⟨(R Z2188 u122 122),Z5740,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z3048 121),Z7229,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4550 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u90 Z1433 90),(R Z5243 u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2386 126),(R (R Z5852 u63 63) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,Z7419,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),(R Z4907 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1656 u94 94),Z5464,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2643,(R Z6783 u28 28),Z2643,Z2643⟩,⟨Z3619,Z7732,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R Z7767 u28 28),(R u1 Z15 1)⟩,⟨Z788,Z4932,Z788,Z788⟩,⟨(R Z1735 u36 36),Z5496,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2667,(R Z6845 u28 28),Z2667,Z2667⟩⟩,⟨⟨Z269,(R Z3958 u117 117),Z269,Z269⟩,⟨(R Z1074 u117 117),(R (R Z5056 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1957,Z5615,Z1957,Z1957⟩,⟨(R Z2900 u64 64),Z7042,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u76 Z467 76),Z4344,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1233 u84 84),(R Z5172 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2245,Z5771,Z2245,Z2245⟩,⟨(R u62 Z3183 62),Z7258,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4608 u117 117),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u62 Z1520 62),Z5278,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2477 u64 64),Z5987,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3469,Z7577,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z4975 u117 117),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1765,Z5519,Z1765,Z1765⟩,⟨(R u100 Z2698 100),Z6892,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u7 Z316 7),Z4112,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u82 Z1109 82),(R Z5092 u84 84),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5640,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u57 Z2937 57),Z7101,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4396,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1358,Z1358⟩,⟨(R u100 (R u76 Z2283 76) 100),(R (R Z5788 u63 63) u127 127),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3317,Z7291,Z3317,Z3317⟩⟩,⟨⟨Z667,Z4684,Z667,Z667⟩,⟨Z1585,Z5304,Z1585,Z1585⟩,⟨(R u57 Z2518 57),(R Z6563 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,Z7604,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,Z5006,Z926,Z926⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5553,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u62 Z2780 62),Z6919,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4166 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R Z5116 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z5718,Z2136,Z2136⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7193,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4466 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1389,Z5229,Z1389,Z1389⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z5816 u63 63) u127 127),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3357,Z7332,Z3357,Z3357⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1637,Z5433,Z1637,Z1637⟩,⟨(R u82 Z2599 82),(R Z6754 u28 28),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3589,(R Z7690 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3860,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R Z991 u18 18) u28 28),Z5027,(R (R Z991 u18 18) u28 28),(R (R Z991 u18 18) u28 28)⟩,⟨Z1894,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1894,Z1894⟩,⟨Z2826,Z6969,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z405 1),Z4214,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1195,(R Z5146 u84 84),Z1195,Z1195⟩,⟨Z2198,Z5744,Z2198,Z2198⟩,⟨Z3071,(R Z7238 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z592 76),Z4562,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1461,Z5258,Z1461,Z1461⟩,⟨(R u126 Z2393 126),(R (R Z5856 u63 63) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3417,(R Z7434 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z740 71),(R Z4912 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),(R Z5469 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2648,Z6807,Z2648,Z2648⟩,⟨Z3635,(R Z7737 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,Z7779,(R u65 Z19 65)⟩,⟨(R u76 Z796 76),(R (R Z4936 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u100 Z1741 100),(R Z5503 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2673,Z6850,Z2673,Z2673⟩⟩,⟨⟨Z291,Z4064,Z291,Z291⟩,⟨Z1079,(R Z5062 u84 84),Z1079,Z1079⟩,⟨Z1975,Z5620,Z1975,Z1975⟩,⟨(R u104 Z2910 104),Z7052,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z473,Z4359,Z473,Z473⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5176 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z2266 u12 12) u36 36),Z5776,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7264,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z637,(R (R Z4618 u63 63) u127 127),Z637,Z637⟩,⟨Z1558,(R (R Z5284 u63 63) u127 127),Z1558,Z1558⟩,⟨(R u104 Z2485 104),Z6049,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3498,(R Z7588 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z4981,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1789 u36 36),Z5536,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2706 100),Z6897,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4120 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1118,(R Z5097 u84 84),Z1118,Z1118⟩,⟨(R u104 (R Z2080 u103 103) 104),(R (R Z5646 u63 63) u127 127),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u57 Z2941 57),Z7126,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z519,Z4411,Z519,Z519⟩,⟨Z1370,Z5208,Z1370,Z1370⟩,⟨(R u76 Z2287 76),Z5799,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3324,Z7298,Z3324,Z3324⟩⟩,⟨⟨Z677,(R (R Z4691 u63 63) u127 127),Z677,Z677⟩,⟨(R Z1601 u127 127),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2547 121),Z6720,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3530,Z7637,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z5012,Z943,Z943⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z5558 u63 63) u127 127),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u62 Z2787 62),Z6923,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4172 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R Z5121 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2159,(R (R Z5724 u63 63) u127 127),Z2159,Z2159⟩,⟨Z3018,Z7199,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z580 76),Z4516,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1393,Z5233,Z1393,Z1393⟩,⟨(R u62 Z2364 62),(R Z5843 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3375,(R Z7356 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4727 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1642,(R (R Z5442 u63 63) u127 127),Z1642,Z1642⟩,⟨Z2613,Z6758,Z2613,Z2613⟩,⟨Z3609,(R Z7695 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R Z5038 u117 117),Z1023,Z1023⟩,⟨Z1924,Z5601,Z1924,Z1924⟩,⟨Z2848,Z6978,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z422 65),Z4244,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1203,(R Z5151 u84 84),Z1203,Z1203⟩,⟨Z2226,(R Z5748 u117 117),Z2226,Z2226⟩,⟨(R (R Z3097 u28 28) u64 64),Z7244,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4574 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1473,Z5263,Z1473,Z1473⟩,⟨(R Z2423 u45 45),Z5860,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3425,(R Z7449 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4917 u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z5474,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,Z6817,Z2655,Z2655⟩,⟨Z3645,(R Z7745 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3732,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z800,Z4956,Z800,Z800⟩,⟨(R u100 Z1749 100),Z5510,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2681,Z6871,Z2681,Z2681⟩⟩,⟨⟨Z296,Z4082,Z296,Z296⟩,⟨(R Z1098 u18 18),(R Z5067 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1995 7),(R (R Z5624 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u104 Z2914 104),Z7061,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4366 u63 63) u127 127),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u121 Z1276 121),(R Z5180 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2273 100),Z5780,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7271,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z652,Z4666,Z652,Z652⟩,⟨Z1574,Z5295,Z1574,Z1574⟩,⟨(R u104 Z2495 104),Z6245,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3505,(R Z7593 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z897 82),Z4986,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u100 Z1794 100),Z5542,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2729,Z6902,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z327 71),(R Z4135 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5651 u63 63) u127 127),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2946 57),Z7175,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4419 u63 63) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1377,Z5215,Z1377,Z1377⟩,⟨(R u109 Z2325 109),(R (R Z5806 u63 63) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3335,Z7321,Z3335,Z3335⟩⟩,⟨⟨Z683,Z4702,Z683,Z683⟩,⟨(R Z1605 u127 127),Z5418,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2563,Z6735,Z2563,Z2563⟩,⟨Z3545,(R Z7649 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3829,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),(R Z5017 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1860 100),Z5570,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u126 Z2809 126),Z6939,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4184 u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1171 71),(R Z5125 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2183 u122 122),Z5736,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3033 57),Z7218,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4542,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1426 76),Z5238,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z5847 u117 117),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3384,Z7393,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4731 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1652,Z5458,Z1652,Z1652⟩,⟨Z2632,Z6773,Z2632,Z2632⟩,⟨Z3615,Z7716,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3874,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z5043 u117 117),Z1044,Z1044⟩,⟨Z1943,Z5606,Z1943,Z1943⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6992 u28 28),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4252 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1217,(R Z5155 u84 84),Z1217,Z1217⟩,⟨Z2234,(R (R Z5752 u63 63) u127 127),Z2234,Z2234⟩,⟨(R Z3119 u122 122),(R Z7248 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z602,Z4580,Z602,Z602⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5267 u63 63) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u109 Z2428 109),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3441,Z7472,Z3441,Z3441⟩⟩,⟨⟨Z774,Z4922,Z774,Z774⟩,⟨(R u65 Z1701 65),(R (R Z5480 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,Z6823,Z2659,Z2659⟩,⟨Z3661,(R Z7751 u28 28),Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33953 ok33953)
