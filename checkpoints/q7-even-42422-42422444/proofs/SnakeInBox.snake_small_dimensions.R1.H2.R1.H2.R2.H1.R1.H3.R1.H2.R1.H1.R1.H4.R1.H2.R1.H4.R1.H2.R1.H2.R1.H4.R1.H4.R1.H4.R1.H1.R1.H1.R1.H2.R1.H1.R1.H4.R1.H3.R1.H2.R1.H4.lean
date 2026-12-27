import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s36329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (node (lf 97318390243469) (lf 1117019159478976540) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1117019159478976596) (lf 7449862223) (lf 7449862223)) (node (lf 136904835899593) (lf 7305658340891777351716) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1433745) (lf 125351036780555) (lf 1433745) (lf 1433745)) (node (lf 105015642841255) (lf 1117019159478976552) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 855780695350837256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974951) (lf 104465954111536) (lf 974951) (lf 974951))) (node (node (lf 85232590831888008332066826) (lf 963880280748900424) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 869299194036617376) (lf 864791189650931766) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6376087583) (lf 8781623033578455236620) (lf 6376087583) (lf 6376087583)) (node (lf 3326221) (lf 1071965575716913222) (lf 3326221) (lf 3326221))) (node (node (lf 10773348921001831055364) (lf 819749693805658140) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729259986953) (lf 9150611983537613340730) (lf 57729259986953) (lf 57729259986953)) (node (lf 107598678076773038304280644) (lf 855771900465643546) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342661))) (node (node (node (lf 106663500660870) (lf 3383707) (lf 106663500660870) (lf 106663500660870)) (node (lf 11745452199) (lf 1008906378532012072) (lf 11745452199) (lf 11745452199)) (node (lf 6510223377) (lf 8486529217773582450784) (lf 6510223377) (lf 6510223377)) (node (lf 892973) (lf 7969930278730879074340) (lf 892973) (lf 892973))) (node (node (lf 5435957261) (lf 1035922479140667403) (lf 5435957261) (lf 5435957261)) (node (lf 1581241) (lf 8412553061706957799468) (lf 1581241) (lf 1581241)) (node (lf 12691900407449987498056) (lf 936853185225162760) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1693419988264583256) (lf 7969885249331675054128) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302559) (lf 126450682986507) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 1035927976699134006) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 6494001593950499291158) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 8781623064364780814404) (lf 3375389) (lf 3375389))) (node (node (lf 127005875298467) (lf 981884780365135900) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107132035271) (lf 8265105220901695832128) (lf 128107132035271) (lf 128107132035271)) (node (lf 61029808136231) (lf 936849887898239002) (lf 61029808136231) (lf 61029808136231)) (lf 3375445))) (node (node (node (lf 40134925950981) (lf 100064618266652) (lf 40134925950981) (lf 40134925950981)) (node (lf 3288670225) (lf 981890277923356712) (lf 3288670225) (lf 3288670225)) (node (lf 14698569923) (lf 1044931878425788464) (lf 14698569923) (lf 14698569923)) (node (lf 7315726385) (lf 972878685722574886) (lf 7315726385) (lf 7315726385))) (node (node (lf 14027202705) (lf 1116992772475125814) (lf 14027202705) (lf 14027202705)) (node (lf 104466155389082) (lf 8486403088396713525292) (lf 104466155389082) (lf 104466155389082)) (node (lf 12765570287955624935450) (lf 8781587002582412951560) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 761917) (lf 122058542874718) (lf 761917) (lf 761917))) (node (node (lf 14966841503) (lf 1008926169741606923) (lf 14966841503) (lf 14966841503)) (node (lf 125357748953282) (lf 864793388674187322) (lf 125357748953282) (lf 125357748953282)) (node (lf 141302345490649) (lf 909828289865531414) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309863) (lf 8781695125257353756746) (lf 3309863) (lf 3309863))) (node (node (lf 10920940892388331929636) (lf 981890277923356700) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8560262142083443769480) (lf 1008916274136907848) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 127008828350631) (lf 7231916398394055458848) (lf 127008828350631) (lf 127008828350631)) (lf 3490139))) (node (node (node (lf 1400971) (lf 126453166161948) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 126450682986536) (lf 12282388643) (lf 12282388643)) (node (lf 65426780905495) (lf 7969714090555602108424) (lf 65426780905495) (lf 65426780905495)) (node (lf 13651122103079349665842) (lf 8560262118987189125158) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1777815) (lf 963875882433953856) (lf 1777815) (lf 1777815)) (node (lf 864796144299327646) (lf 9150566939844758159404) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241869853) (lf 7305676342096147333132) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 999910180299456586) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 1117018061242564708) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 1008908577555513402) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859683) (lf 7453376400973216923670) (lf 1859683) (lf 1859683)) (lf 3359035)) (node (node (lf 1417261) (lf 126450682986524) (lf 1417261) (lf 1417261)) (node (lf 14832771269) (lf 8486529204579442917448) (lf 14832771269) (lf 14832771269)) (node (lf 7047274569) (lf 1071961175657136160) (lf 7047274569) (lf 7047274569)) (lf 3424615)))) (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (node (lf 96768634421388) (lf 900814488306286632) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040730831) (lf 8412724221582542372950) (lf 16040730831) (lf 16040730831)) (node (lf 1117020816129425608) (lf 855780697229885476) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695883) (lf 136347495235595) (lf 1695883) (lf 1695883)) (node (lf 135802505322647) (lf 7896026213243641315372) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798001593970114710) (lf 7969786148149640167432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 972878686393663536) (lf 7986798647) (lf 7986798647))) (node (node (lf 119859250946186) (lf 1026930675532202056) (lf 119859250946186) (lf 119859250946186)) (node (lf 1153027619828400288) (lf 8486367065097252634678) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025195735) (lf 8781343815899115896854) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260687) (lf 1071975471321563224) (lf 3260687) (lf 3260687))) (node (node (lf 15369347237) (lf 94563637493788) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745221) (lf 8043681241621995257920) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108474425509) (lf 828755800259641370) (lf 128108474425509) (lf 128108474425509)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 16040452263) (lf 864793387331960872) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 792708309060026376) (lf 123709085573321) (lf 123709085573321)) (node (lf 909391) (lf 855780697364103206) (lf 909391) (lf 909391))) (node (node (lf 3288604689) (lf 1116987274916986924) (lf 3288604689) (lf 3288604689)) (node (lf 1531963) (lf 864785692092792876) (lf 1531963) (lf 1531963)) (node (lf 136903762043081) (lf 7969876220142187741192) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456473) (lf 7969930285327948841008) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2080595991) (lf 981902375571374166) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 8486466144289054965814) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 828759098526138390) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490077) (lf 8560226107782356140102) (lf 3490077) (lf 3490077))) (node (node (lf 1035927981061849222) (lf 864793387331960860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013061) (lf 8265123235300205346880) (lf 119311039013061) (lf 119311039013061)) (node (lf 108203214782563847118569510) (lf 999903581216423962) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3490133))) (node (node (node (lf 79791760605864921497911300) (lf 105557411463179) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 106114751766673) (lf 1116998268757737512) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308438262711230546) (lf 828739306377019400) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1657385143260479536) (lf 891817190964641830) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 47832446984211) (lf 981886982677020730) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094124061) (lf 1008900880974118956) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 8560289124092278980616) (lf 122610245066955) (lf 122610245066955)) (node (lf 210014640652382) (lf 909834889216999492) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 53330676293661) (lf 1117012562409111563) (lf 53330676293661) (lf 53330676293661)) (node (lf 98530627489893313900199942) (lf 8412580091001303466042) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345490593) (lf 1044936278686892054) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195179) (lf 8560289163674697580624) (lf 3195179) (lf 3195179))) (node (node (lf 90067113590792198824411146) (lf 1116998268757737500) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698537163) (lf 8043744296414825070664) (lf 14698537163) (lf 14698537163)) (node (lf 135805189808295) (lf 104465953980448) (lf 135805189808295) (lf 135805189808295)) (lf 3277151))) (node (node (node (lf 9887580933094851559428) (lf 100064618266664) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466533) (lf 1026938369496236072) (lf 1466533) (lf 1466533)) (node (lf 119311441748167) (lf 855774098280972296) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 7305703380186586021930) (lf 1859795) (lf 1859795))) (node (node (lf 1515681) (lf 1008911878707740736) (lf 1515681) (lf 1515681)) (node (lf 1581121) (lf 8486529189186280128556) (lf 1581121) (lf 1581121)) (node (lf 15101305051) (lf 882806691430170636) (lf 15101305051) (lf 15101305051)) (node (lf 3547567) (lf 1044949475108126800) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 94560953106460) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 8043744288718243676218) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6913024035) (lf 8781541974282720559126) (lf 6913024035) (lf 6913024035)) (lf 3522875)) (node (node (lf 59926403964965) (lf 1026938369496236060) (lf 59926403964965) (lf 59926403964965)) (node (lf 120960239353996) (lf 1026938369496236116) (lf 120960239353996) (lf 120960239353996)) (node (lf 8121032805) (lf 7674737335355692335136) (lf 8121032805) (lf 8121032805)) (lf 3408241)))) (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 7449485359) (lf 1008900880973791272) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 9150611998930776129622) (lf 14966972615) (lf 14966972615)) (node (lf 16040681643) (lf 104465954013220) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433759) (lf 900814492802809900) (lf 1433759) (lf 1433759)) (node (lf 9076626847213796245654) (lf 8486322023603420708908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882133) (lf 882806691161735176) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130743) (lf 891817191635730480) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537319477261) (lf 1117002667811340360) (lf 33537319477261) (lf 33537319477261)) (node (lf 6644342851) (lf 8043681236124437119030) (lf 6644342851) (lf 6644342851)) (node (lf 122610245099727) (lf 7674566193072293806102) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211543) (lf 8560181070686570725444) (lf 3211543) (lf 3211543))) (node (node (lf 30239724216359) (lf 1026915279751708700) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852041) (lf 9150485886046581620800) (lf 48933703852041) (lf 48933703852041)) (node (lf 1044961022799544484) (lf 8781415875692177211418) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3195211))) (node (node (node (lf 188423) (lf 117656804573195) (lf 188423) (lf 188423)) (node (lf 35737416622125) (lf 981886979388424232) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085524113) (lf 792723702222815268) (lf 123709085524113) (lf 123709085524113)) (node (lf 131407076245678) (lf 8191147093527231856678) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10805715085) (lf 100064618512438) (lf 10805715085) (lf 10805715085)) (node (lf 11584825526706189451290) (lf 8412580083304722071596) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101272265) (lf 7674737322161552801800) (lf 15101272265) (lf 15101272265)) (node (lf 1153058410315186392) (lf 8781623053369664536624) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10805829783) (lf 1026938371845161046) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021381) (lf 9150566945342316298294) (lf 55531042021381) (lf 55531042021381)) (node (lf 12986944728738600517712) (lf 7453277321781414592534) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244321) (lf 8781623065464292442182) (lf 3244321) (lf 3244321))) (node (node (lf 57727112241189) (lf 981886979388424220) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 8412724209487914467392) (lf 128106595131529) (lf 128106595131529)) (node (lf 135805726957799) (lf 8781587012478017601562) (lf 135805726957799) (lf 135805726957799)) (lf 3490135))) (node (node (node (lf 109960827576454) (lf 117657073008668) (lf 109960827576454) (lf 109960827576454)) (node (lf 105564995960976) (lf 1008916274136809512) (lf 105564995960976) (lf 105564995960976)) (node (lf 1761367) (lf 828744803935240200) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 7969876236634862157862) (lf 974965) (lf 974965))) (node (node (lf 84023517546408279781031942) (lf 1035930175722176523) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405495) (lf 8043744281021662281772) (lf 106115691405495) (lf 106115691405495)) (node (lf 999920078253867210) (lf 8191029985643268849676) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17249018081) (lf 1044942878038360132) (lf 17249018081) (lf 17249018081))) (node (node (lf 12953329823) (lf 1035951068658057312) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821735768159698950) (lf 7896107285733515526202) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709622460577) (lf 972881983183716374) (lf 123709622460577) (lf 123709622460577)) (lf 3457325)) (node (node (lf 11745468587) (lf 1008916274136809500) (lf 11745468587) (lf 11745468587)) (node (lf 1794251) (lf 9150548940839411433544) (lf 1794251) (lf 1794251)) (node (lf 9076843046387410583718) (lf 936849888300892192) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490145))) (node (node (node (lf 139275) (lf 109960491499560) (lf 139275) (lf 139275)) (node (lf 30239992635415) (lf 1026940568519524392) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 8560027915313891016712) (lf 119311441649815) (lf 119311441649815)) (node (lf 991349) (lf 1044936280029069354) (lf 991349) (lf 991349))) (node (node (lf 1777849) (lf 1035933476472012864) (lf 1777849) (lf 1777849)) (node (lf 175926222913568) (lf 7379535399074901999670) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690034775) (lf 999900281742016524) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227913) (lf 1071975470918910040) (lf 3227913) (lf 3227913))) (node (node (lf 12013854883) (lf 109955994943516) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964805) (lf 9150548933142830039098) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369789603) (lf 8781587010278994346006) (lf 15369789603) (lf 15369789603)) (lf 3440961)) (node (node (lf 90673421238059478307651620) (lf 1026940568519524380) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465223) (lf 1026940568519524436) (lf 5436465223) (lf 5436465223)) (node (lf 57731139051561) (lf 7969930276531855818784) (lf 57731139051561) (lf 57731139051561)) (lf 3539313)))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 11879702699) (lf 837769590141796392) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 9150593986731289870426) (lf 1712209) (lf 1712209)) (node (lf 15973564586) (lf 1044936279626416164) (lf 15973564586) (lf 15973564586))) (node (node (lf 1187857) (lf 981879282806915083) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 837764094328520748) (lf 16711622839) (lf 16711622839)) (node (lf 53332287332425) (lf 972878683709308936) (lf 53332287332425) (lf 53332287332425)) (node (lf 1117028512710705334) (lf 7969876242132420296752) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10478164998020239958042) (lf 123154362794068) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 13356277955) (lf 9150485880549023481910) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708973726) (lf 6125057705276382412822) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326231) (lf 8560226106682844512324) (lf 3326231) (lf 3326231))) (node (node (lf 88859811084653856798556166) (lf 864791188308672540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125765) (lf 1026926274868314176) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731273482311) (lf 104465953931290) (lf 57731273482311) (lf 57731273482311)) (lf 3211601))) (node (node (node (lf 1237127) (lf 9060024348) (lf 1237127) (lf 1237127)) (node (lf 35737416605737) (lf 1116994970222805032) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 1071947978631921702) (lf 6107603027) (lf 6107603027)) (node (lf 7449944145) (lf 882806693175001126) (lf 7449944145) (lf 7449944145))) (node (node (lf 11879456905) (lf 1026920777309929483) (lf 11879456905) (lf 11879456905)) (node (lf 105015911211163) (lf 7896107278036934131756) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 8781541966586139164680) (lf 1794139) (lf 1794139)) (node (lf 1153058409375531192) (lf 108864403341382) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12819095707) (lf 1035945571368353878) (lf 12819095707) (lf 12819095707)) (node (lf 13490495683) (lf 8486529194683838267446) (lf 13490495683) (lf 13490495683)) (node (lf 12986944727638820388896) (lf 8781442895090918227990) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309861) (lf 7969930299621600002122) (lf 3309861) (lf 3309861))) (node (node (lf 26940786647049) (lf 1116994970222805020) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769540) (lf 9150611986836148224064) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 135805324288167) (lf 7305658338692754096160) (lf 135805324288167) (lf 135805324288167)) (lf 3359067))) (node (node (node (lf 352267) (lf 123151744991243) (lf 352267) (lf 352267)) (node (lf 1499315) (lf 117653516222504) (lf 1499315) (lf 1499315)) (node (lf 65426915254343) (lf 828747002958528520) (lf 65426915254343) (lf 65426915254343)) (node (lf 974899) (lf 8560181054193896308774) (lf 974899) (lf 974899))) (node (node (lf 963870386419851398) (lf 105558753935367) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115691372703) (lf 9150548925446248644652) (lf 106115691372703) (lf 106115691372703)) (node (lf 999919527894007962) (lf 8191075021639542636556) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162371) (lf 999907981276201030) (lf 3162371) (lf 3162371))) (node (node (lf 15101075617) (lf 1117015862219309152) (lf 15101075617) (lf 15101075617)) (node (lf 118211393167559) (lf 8486403096093294919738) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445746397716005191840) (lf 7305793441184017317910) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3359031)) (node (node (lf 102816082649251) (lf 117653516222492) (lf 102816082649251) (lf 102816082649251)) (node (lf 14832771275) (lf 9150566955237920948296) (lf 14832771275) (lf 14832771275)) (node (lf 7047274597) (lf 1071957877122252832) (lf 7047274597) (lf 7047274597)) (lf 3424613))) (node (node (node (lf 81605370723245044590002182) (lf 117653515862027) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512780695877238806) (lf 1035951066443415592) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804653068487) (lf 7674593206973476683784) (lf 135804653068487) (lf 135804653068487)) (node (lf 991351) (lf 7969885246033140170794) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 1116998268757737483) (lf 1269787) (lf 1269787)) (node (lf 141300197744817) (lf 8412553067204515938358) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338127) (lf 7969903243938975268876) (lf 6510338127) (lf 6510338127)) (node (lf 3178765) (lf 936857586895552582) (lf 3178765) (lf 3178765))) (node (node (lf 8338730055520019054755) (lf 123151745089564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874311) (lf 9150566947541339553850) (lf 57729796874311) (lf 57729796874311)) (node (lf 1859779) (lf 8781650060673777647638) (lf 1859779) (lf 1859779)) (lf 3547567)) (node (node (lf 90673421238059478307602444) (lf 1035951066443415580) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6375989323) (lf 1035951066443415636) (lf 6375989323) (lf 6375989323)) (node (lf 66527500509225) (lf 8560262115688654241824) (lf 66527500509225) (lf 66527500509225)) (lf 3506547))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 96768634470564) (lf 819749693805658152) (lf 96768634470564) (lf 96768634470564)) (node (lf 14027448523) (lf 8412697199984778100822) (lf 14027448523) (lf 14027448523)) (node (lf 1117020816129425608) (lf 7969741127546529169444) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695889) (lf 125353654517800) (lf 1695889) (lf 1695889)) (node (lf 105015642841239) (lf 7084369473998944649260) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 7231916385199915925512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974935) (lf 882806693846089776) (lf 974935) (lf 974935))) (node (node (lf 120409073901723) (lf 1008916274136809479) (lf 120409073901723) (lf 120409073901723)) (node (lf 1153027620231119024) (lf 8043645207327418089526) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6376054863) (lf 828747003898052630) (lf 6376054863) (lf 6376054863)) (node (lf 3162383) (lf 972891881472720976) (lf 3162383) (lf 3162383))) (node (node (lf 11611185315) (lf 837764092583575580) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852101) (lf 9150620990736868098106) (lf 48933703852101) (lf 48933703852101)) (node (lf 107598678076773038304280612) (lf 7674566195271317061658) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162439))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 12819226795) (lf 1026920777309929512) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502259728) (lf 9150612004428334268512) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7315693613) (lf 8191327236412815376420) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731785) (lf 1116987273641295879) (lf 2214731785) (lf 2214731785)) (node (lf 16711688377) (lf 8486340038001930223660) (lf 16711688377) (lf 16711688377)) (node (lf 123709622509769) (lf 972881982244192264) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693419988130267224) (lf 8191246178216592326704) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 2214846491) (lf 136348502523988) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 1116992771199762486) (lf 14161600707) (lf 14161600707)) (node (lf 53332690051161) (lf 828753600967917590) (lf 53332690051161) (lf 53332690051161)) (node (lf 3391773) (lf 7674755370644922777670) (lf 3391773) (lf 3391773))) (node (node (lf 127005875364007) (lf 1008906378532012060) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 8412679173491640680512) (lf 114912455614601) (lf 114912455614601)) (node (lf 108203214782563847118798918) (lf 972878684917268506) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391829))) (node (node (node (lf 40134926016521) (lf 100059182235659) (lf 40134926016521) (lf 40134926016521)) (node (lf 4362477585) (lf 1008911876090232872) (lf 4362477585) (lf 4362477585)) (node (lf 119861130453186) (lf 12752191605) (lf 119861130453186) (lf 119861130453186)) (node (lf 7315529777) (lf 999900283486847014) (lf 7315529777) (lf 7315529777))) (node (node (lf 1812127763) (lf 864793387331960843) (lf 1812127763) (lf 1812127763)) (node (lf 102816283967642) (lf 9150485875051465343020) (lf 102816283967642) (lf 102816283967642)) (node (lf 12765561280206010400794) (lf 8191327221019652587528) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1711431637323710524) (lf 127556101013608) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1318945) (lf 1026940568519524363) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 7896071256936496496698) (lf 1630279) (lf 1630279)) (node (lf 123710025179297) (lf 936849887629803542) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326247) (lf 8191327260602071187536) (lf 3326247) (lf 3326247))) (node (node (lf 10920940892388331929608) (lf 1008911876090232860) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1663051) (lf 1026930672914825288) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 7305703374689027883040) (lf 135805726941383) (lf 135805726941383)) (lf 3539291))) (node (node (node (lf 1663115) (lf 136348502523932) (lf 1663115) (lf 1663115)) (node (lf 12550824099) (lf 136347495596072) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 6125057697579801018376) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 8781623047872106397734) (lf 2023651) (lf 2023651))) (node (node (lf 12416376969) (lf 963875879145439243) (lf 12416376969) (lf 12416376969)) (node (lf 864796144299262110) (lf 8412724198492798189612) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510321749) (lf 855780695619272716) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 1044946176573243466) (lf 3449251) (lf 3449251))) (node (node (lf 2886000675) (lf 1117019160485757030) (lf 2886000675) (lf 2886000675)) (node (lf 7896134315035445444742) (lf 1026922976333430842) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6913040483) (lf 7674737329858134196246) (lf 6913040483) (lf 6913040483)) (lf 3391803)) (node (node (lf 26941055131685) (lf 136347495596060) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027366541) (lf 9150611991234194735176) (lf 14027366541) (lf 14027366541)) (node (lf 7047274537) (lf 7674728328156437577760) (lf 7047274537) (lf 7047274537)) (lf 3457383)))) (node (node (node (node (lf 548871) (lf 3539321) (lf 548871) (lf 548871)) (node (lf 1433647) (lf 94563637493800) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 8486511197877514797142) (lf 13893198023) (lf 13893198023)) (node (lf 136355080093896) (lf 7305703376888051138596) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302663) (lf 136348770959400) (lf 1302663) (lf 1302663)) (node (lf 7010591510958326464662) (lf 8043600165833586163756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 8191147077034557440008) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 999900284157935664) (lf 7986667575) (lf 7986667575))) (node (node (lf 981886983952621706) (lf 1035937874518523976) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1597507) (lf 9150449851752004452406) (lf 1597507) (lf 1597507)) (node (lf 123710025195679) (lf 828750302432985110) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293455) (lf 1071984267414585448) (lf 3293455) (lf 3293455))) (node (node (lf 125355869642914) (lf 963864884028997660) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166948361) (lf 8265042170506912530496) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474179749) (lf 7305676349792728727578) (lf 128108474179749) (lf 128108474179749)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 16040583343) (lf 900822184887795752) (lf 16040583343) (lf 16040583343)) (node (lf 15101206729) (lf 101164197519368) (lf 15101206729) (lf 15101206729)) (node (lf 909359) (lf 7305703377987562766374) (lf 909359) (lf 909359))) (node (node (lf 5436088337) (lf 837769590141796363) (lf 5436088337) (lf 5436088337)) (node (lf 1414163272303001642) (lf 7896071249239915102252) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 14564384969) (lf 8191237149027105013768) (lf 14564384969) (lf 14564384969)) (node (lf 141303956185305) (lf 8781587024572645507120) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 6375596059) (lf 1008923973335646294) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 9150548930943806783542) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 855780696290361366) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522845) (lf 8781587036667273412678) (lf 3522845) (lf 3522845))) (node (node (lf 1035927981531652230) (lf 900822184887795740) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035269) (lf 8412697187890150195264) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407277777123) (lf 8781532969282489057306) (lf 131407277777123) (lf 131407277777123)) (lf 3539285))) (node (node (node (lf 9740205152082650513412) (lf 109960223064092) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 864788446912544912) (lf 109956800512040) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308436063486623812) (lf 6051207670890045292552) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1657385143260282928) (lf 1044939578295517222) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10256632915856606773254) (lf 1008908580172857402) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362575917) (lf 1026915279752036396) (lf 4362575917) (lf 4362575917)) (node (lf 122610245066907) (lf 6493929530858903093260) (lf 122610245066907) (lf 122610245066907)) (node (lf 25636552814) (lf 936856486981271620) (lf 25636552814) (lf 25636552814))) (node (node (lf 10625612834976808796176) (lf 1117012563684425818) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217785703672605851654) (lf 8486367067296275890234) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961617) (lf 1071957876451164182) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244331) (lf 8781650092559614853200) (lf 3244331) (lf 3244331))) (node (node (lf 10994466657705893576714) (lf 109956800512028) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695947) (lf 8265105225299742343240) (lf 1695947) (lf 1695947)) (node (lf 9076870068535266394310) (lf 882806692772347936) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3318163))) (node (node (node (lf 9887652990688889487364) (lf 105562176487464) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1515685) (lf 1035945568885194792) (lf 1515685) (lf 1515685)) (node (lf 122610110881991) (lf 7305649318299359805448) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 104465954062378) (lf 1859763) (lf 1859763))) (node (node (lf 1777825) (lf 1008911876090232843) (lf 1777825) (lf 1777825)) (node (lf 175926223011888) (lf 9150611975841031946284) (lf 175926223011888) (lf 175926223011888)) (node (lf 1810651) (lf 891813890684928012) (lf 1810651) (lf 1810651)) (node (lf 3383707) (lf 1071971072872398928) (lf 3383707) (lf 3383707))) (node (node (lf 12013838499) (lf 100059182333980) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 8265105217603160948794) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504023779) (lf 8191264178321450680342) (lf 15504023779) (lf 15504023779)) (lf 3350935)) (node (node (lf 26941055082509) (lf 1035945568885194780) (lf 26941055082509) (lf 26941055082509)) (node (lf 120959836651660) (lf 1035945568885194836) (lf 120959836651660) (lf 120959836651660)) (node (lf 7047258185) (lf 7969885240535582031904) (lf 7047258185) (lf 7047258185)) (lf 3441009)))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 3154468903) (lf 1026915279751708712) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 9150621006130030886998) (lf 16040714439) (lf 16040714439)) (node (lf 15235375275) (lf 891813892295540772) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695903) (lf 94563637493771) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651826838) (lf 9150404810258172526636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 891813890416492552) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781975) (lf 972881984928546864) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129505521677) (lf 1117002668079775816) (lf 51129505521677) (lf 51129505521677)) (node (lf 5033746499) (lf 8265042165009354391606) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099679) (lf 7969714098252183502870) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227927) (lf 8781541999571487998020) (lf 3227927) (lf 3227927))) (node (node (lf 56628540153895) (lf 1035922479140667420) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874249) (lf 963875879145603136) (lf 57729796874249) (lf 57729796874249)) (node (lf 125909249589412) (lf 7305703371390492999706) (lf 125909249589412) (lf 125909249589412)) (lf 3244363))) (node (node (node (lf 319495) (lf 123154362793995) (lf 319495) (lf 319495)) (node (lf 35737416622121) (lf 1008908577555300392) (lf 35737416622121) (lf 35737416622121)) (node (lf 1008921229322158224) (lf 792724801734443046) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7449976937) (lf 8560081975002093977638) (lf 7449976937) (lf 7449976937))) (node (node (lf 11879456909) (lf 963870384875814966) (lf 11879456909) (lf 11879456909)) (node (lf 1414162721943142426) (lf 8486367059599694495788) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16711950553) (lf 7969885227341442498568) (lf 16711950553) (lf 16711950553)) (node (lf 1153058410315186360) (lf 8560289146082511536176) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12819112095) (lf 1026938369496236043) (lf 12819112095) (lf 12819112095)) (node (lf 11953868501719538221060) (lf 8412724203990356328502) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 12986944728738600517664) (lf 7969786155846221561878) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277089) (lf 8560289158177139441734) (lf 3277089) (lf 3277089))) (node (node (lf 26940786663433) (lf 1008908577555300380) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668971721) (lf 8486511185782886891584) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407277777095) (lf 8781623041275036631066) (lf 131407277777095) (lf 131407277777095)) (lf 3178841))) (node (node (node (lf 1138699) (lf 119852807454731) (lf 1138699) (lf 1138699)) (node (lf 105564995944592) (lf 1026930672914726952) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106587207) (lf 7305586267904576503816) (lf 48934106587207) (lf 48934106587207)) (node (lf 958515) (lf 7674737338654227218470) (lf 958515) (lf 958515))) (node (node (lf 12282224791) (lf 1116994970222805003) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405487) (lf 8265105209906579554348) (lf 106115691405487) (lf 106115691405487)) (node (lf 999920078253867162) (lf 8781325796003048243212) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17249018049) (lf 909835988728627270) (lf 17249018049) (lf 17249018049))) (node (node (lf 15100813471) (lf 1035951066443415563) (lf 15100813471) (lf 15100813471)) (node (lf 113812943986883) (lf 8043681238323460374586) (lf 113812943986883) (lf 113812943986883)) (node (lf 141302345375905) (lf 999903580947988502) (lf 141302345375905) (lf 141302345375905)) (lf 3506477)) (node (node (lf 102815948431523) (lf 1026930672914726940) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198019) (lf 8265123239698251857992) (lf 13893198019) (lf 13893198019)) (node (lf 9076870068535266164902) (lf 972878685319921696) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3514795))) (node (node (node (lf 385055) (lf 9060384808) (lf 385055) (lf 385055)) (node (lf 65424633159703) (lf 1035947767908483112) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976631495) (lf 6494001586253917896712) (lf 122609976631495) (lf 122609976631495)) (node (lf 958565) (lf 1071957877793341482) (lf 958565) (lf 958565))) (node (node (lf 14564139169) (lf 1035933474257109003) (lf 14564139169) (lf 14564139169)) (node (lf 1441187618913386528) (lf 837769591886659638) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510338139) (lf 1044936278015803404) (lf 6510338139) (lf 6510338139)) (node (lf 3260681) (lf 1044957171689521246) (lf 3260681) (lf 3260681))) (node (node (lf 15235080355) (lf 5637472284) (lf 15235080355) (lf 15235080355)) (node (lf 57729259987013) (lf 8265123232001670463546) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892579) (lf 8191327228716233981974) (lf 1892579) (lf 1892579)) (lf 3473729)) (node (node (lf 90673421184014633310388236) (lf 1035947767908483100) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6376005711) (lf 1035947767908483156) (lf 6376005711) (lf 6376005711)) (node (lf 8121032777) (lf 8191291205416773091360) (lf 8121032777) (lf 8121032777)) (lf 3359091)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 11879702695) (lf 864791188308672552) (lf 11879702695) (lf 11879702695)) (node (lf 5436465225) (lf 8486529214475047567450) (lf 5436465225) (lf 5436465225)) (node (lf 15168258218) (lf 1044939578161299492) (lf 15168258218) (lf 15168258218))) (node (node (lf 1140957193) (lf 1008900883591462956) (lf 1140957193) (lf 1140957193)) (node (lf 12953526455) (lf 7896044227642150830124) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769429) (lf 999900281473581064) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 8560172052492199690288) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 123154631229524) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624713411) (lf 981884780365381686) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708908190) (lf 6493992586751244533782) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162395) (lf 8781587035567761784900) (lf 3162395) (lf 3162395))) (node (node (lf 88859811120682653817520134) (lf 900819985864507420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147973) (lf 1035933474257272896) (lf 128106595147973) (lf 128106595147973)) (node (lf 61029942616135) (lf 882806692369694746) (lf 61029942616135) (lf 61029942616135)) (lf 3244369))) (node (node (node (lf 1368199) (lf 2684583947) (lf 1368199) (lf 1368199)) (node (lf 3288703017) (lf 900825483422728232) (lf 3288703017) (lf 3288703017)) (node (lf 6107619411) (lf 101166881873968) (lf 6107619411) (lf 6107619411)) (node (lf 7449944113) (lf 891813892429758502) (lf 7449944113) (lf 7449944113))) (node (node (lf 14026940553) (lf 1035927978913873974) (lf 14026940553) (lf 14026940553)) (node (lf 102816351084699) (lf 8043681230626878980140) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 7969930263337716285448) (lf 52232909840411) (lf 52232909840411)) (node (lf 958525) (lf 111063426596938) (lf 958525) (lf 958525))) (node (node (lf 14966579355) (lf 1117010364392734806) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 9150611981338590085174) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025212121) (lf 104465953898518) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162407) (lf 8191291228506517274698) (lf 3162407) (lf 3162407))) (node (node (lf 57727649128485) (lf 900825483422728220) (lf 57727649128485) (lf 57727649128485)) (node (lf 7969930299079227113608) (lf 9150620994035402981440) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108608413863) (lf 7674593220167616217120) (lf 128108608413863) (lf 128108608413863)) (lf 3391835))) (node (node (node (lf 614411) (lf 123154631229468) (lf 614411) (lf 614411)) (node (lf 1532083) (lf 119852807913512) (lf 1532083) (lf 1532083)) (node (lf 48934106488855) (lf 828750301493461000) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 7969930279830390702118) (lf 811091) (lf 811091))) (node (node (lf 1319063) (lf 105562176651328) (lf 1319063) (lf 1319063)) (node (lf 105015911309487) (lf 8265123224305089069100) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810525) (lf 855774098549407756) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 1044943977549987910) (lf 3187075) (lf 3187075))) (node (node (lf 123708011454609) (lf 1035953265466703883) (lf 123708011454609) (lf 123708011454609)) (node (lf 127008023060679) (lf 9150485882748046737466) (lf 127008023060679) (lf 127008023060679)) (node (lf 9445746397716005126304) (lf 7674728322658879438870) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3408183)) (node (node (lf 12550791339) (lf 119852807913500) (lf 12550791339) (lf 12550791339)) (node (lf 14027415693) (lf 8412724213885960978504) (lf 14027415693) (lf 14027415693)) (node (lf 66527500755045) (lf 936853186835775520) (lf 66527500755045) (lf 66527500755045)) (lf 3457381))) (node (node (node (lf 1187979) (lf 123154362794024) (lf 1187979) (lf 1187979)) (node (lf 101717107957927) (lf 1117015860944044072) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 7969741112153366380552) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147495) (lf 8781541985277836836906) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437673631771) (lf 109960223162440) (lf 32437673631771) (lf 32437673631771)) (node (lf 141300197695665) (lf 8486340043499488362550) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338079) (lf 8191291194421656813580) (lf 6510338079) (lf 6510338079)) (node (lf 3195149) (lf 972886383914582086) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 125351036780572) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 8412724206189379584058) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859747) (lf 8781695096670051434518) (lf 1859747) (lf 1859747)) (lf 3178821)) (node (node (lf 97318390292645) (lf 1117015860944044060) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1117015860944044116) (lf 7449731147) (lf 7449731147)) (node (lf 136904835916005) (lf 8781650066171335786528) (lf 136904835916005) (lf 136904835916005)) (lf 3539315))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 96768634470540) (lf 837764092583575592) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027448519) (lf 8486484176279750525014) (lf 14027448519) (lf 14027448519)) (node (lf 136355080093924) (lf 8560036937906308562980) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302667) (lf 126452897726504) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 7379517379178834346028) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 7305703361494888349704) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974903) (lf 891813893100847152) (lf 974903) (lf 974903))) (node (node (lf 102265185853578) (lf 1008916276754251848) (lf 102265185853578) (lf 102265185853578)) (node (lf 1153027620231119008) (lf 8265006136212335362102) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6376054815) (lf 855768601662275606) (lf 6376054815) (lf 6376054815)) (node (lf 3211535) (lf 999913479236993104) (lf 3211535) (lf 3211535))) (node (node (lf 125905692565667) (lf 864785690750451740) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 900825484228100160) (lf 57729796874309) (lf 57729796874309)) (node (lf 107598678076773038304034852) (lf 8781370839695903424538) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3211591))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 16040452267) (lf 1035927976698888232) (lf 16040452267) (lf 16040452267)) (node (lf 14027448521) (lf 9150621011627589025888) (lf 14027448521) (lf 14027448521)) (node (lf 1957999) (lf 828755801064947750) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 1116987274648551468) (lf 3288473609) (lf 3288473609)) (node (lf 2039993) (lf 9150422824656682041388) (lf 2039993) (lf 2039993)) (node (lf 136904298930391) (lf 7305793433487435923464) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956300009) (lf 8560181059691454447664) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 2214846487) (lf 136347495596043) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 8265105215404137693238) (lf 15235342531) (lf 15235342531)) (node (lf 53332690051105) (lf 7305658333195195957270) (lf 53332690051105) (lf 53332690051105)) (node (lf 3440925) (lf 8781560015069509140550) (lf 3440925) (lf 3440925))) (node (node (lf 819750800901554310) (lf 1026920777309929500) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107668906183) (lf 8486466149786613104704) (lf 128107668906183) (lf 128107668906183)) (node (lf 108203214782563847118798886) (lf 999900282681540634) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424597))) (node (node (node (lf 9740061023700435124228) (lf 102263641554972) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 91880723694654925561987088) (lf 1026926274868150312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972369477) (lf 107764488511556) (lf 48933972369477) (lf 48933972369477)) (node (lf 7047094321) (lf 1044936279760633894) (lf 7047094321) (lf 7047094321))) (node (node (lf 1237015) (lf 102260219002891) (lf 1237015) (lf 1237015)) (node (lf 4362575931) (lf 963864884029325356) (lf 4362575931) (lf 4362575931)) (node (lf 12765570287405265141786) (lf 8560262102494514708488) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2105565) (lf 130854635896942) (lf 2105565) (lf 2105565))) (node (node (lf 35736342749213) (lf 1035947767908483083) (lf 35736342749213) (lf 35736342749213)) (node (lf 56630151028807) (lf 8043645209526441345082) (lf 56630151028807) (lf 56630151028807)) (node (lf 141302345490641) (lf 972878684648833046) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424553) (lf 8560262142076933308496) (lf 3424553) (lf 3424553))) (node (node (lf 10920940892388331913224) (lf 1026926274868150300) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1486230763019452426) (lf 1035937872303784008) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 135805726941351) (lf 7969786161343779700768) (lf 135805726941351) (lf 135805726941351)) (lf 3162463))) (node (node (node (lf 1155085) (lf 136347495137291) (lf 1155085) (lf 1155085)) (node (lf 12416606373) (lf 981902372551442472) (lf 12416606373) (lf 12416606373)) (node (lf 103367511432038939215151126) (lf 6493992579054663139336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 8781650069469870669862) (lf 2023635) (lf 2023635))) (node (node (lf 14563860617) (lf 963875882702389312) (lf 14563860617) (lf 14563860617)) (node (lf 864796144030826654) (lf 8486511174787770613804) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321693) (lf 7305703363693911605260) (lf 6510321693) (lf 6510321693)) (node (lf 3482023) (lf 972891881070067792) (lf 3482023) (lf 3482023))) (node (node (lf 6644097059) (lf 1117019159478976523) (lf 6644097059) (lf 6644097059)) (node (lf 8486430125394151096454) (lf 1035930175722389562) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778806339) (lf 7969885235038023893014) (lf 6778806339) (lf 6778806339)) (lf 3440955)) (node (node (lf 26941055131661) (lf 981902372551442460) (lf 26941055131661) (lf 26941055131661)) (node (lf 120960239354052) (lf 9150620998433449492552) (lf 120960239354052) (lf 120960239354052)) (node (lf 66527500755017) (lf 7969876233336327274528) (lf 66527500755017) (lf 66527500755017)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 3288719403) (lf 963864884028997672) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 9150593984532266614870) (lf 14966972619) (lf 14966972619)) (node (lf 136355080077512) (lf 7969786163542802956324) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433735) (lf 864785690750451723) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651925158) (lf 8264961094718503436332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 8560081958509419560968) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 1044936280431722544) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236557) (lf 1035937872303685643) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 900819986669961270) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 855771900197208086) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326223) (lf 7674737355146901635140) (lf 3326223) (lf 3326223))) (node (node (lf 1368103) (lf 981879282806915100) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 8412616123096857378880) (lf 57729259970569) (lf 57729259970569)) (node (lf 127558718603460) (lf 7674611231267590848538) (lf 127558718603460) (lf 127558718603460)) (lf 3342663))) (node (node (node (lf 1105927) (lf 105562176487435) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 102260219002920) (lf 1450033) (lf 1450033)) (node (lf 14027399313) (lf 891787500862357512) (lf 14027399313) (lf 14027399313)) (node (lf 16040911055) (lf 7674638259462424887334) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 864791188308672523) (lf 5436219409) (lf 5436219409)) (node (lf 1414163272303001626) (lf 8043645201829859950636) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 16711885015) (lf 8560172030501967134728) (lf 16711885015) (lf 16711885015)) (node (lf 141303956185273) (lf 8191327243009885143088) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6375596055) (lf 1008923970718318603) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 8412697182392592056374) (lf 1613893) (lf 1613893)) (node (lf 53332555800609) (lf 7231916392896497319958) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178785) (lf 8191327255104513048646) (lf 3178785) (lf 3178785))) (node (node (lf 26940786663461) (lf 102260219002908) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 8486484164185122619456) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608643271) (lf 7674737332057157451802) (lf 128108608643271) (lf 128108608643271)) (lf 3359063))) (node (node (node (lf 9740205152083120300038) (lf 9060384796) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 105564995961004) (lf 963880277192015912) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544308438262509879364) (lf 6124994647185017716744) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1657385142991847472) (lf 1071961176059789350) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10256777031044682629126) (lf 1008908580441292858) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575901) (lf 1035922479140995116) (lf 4362575901) (lf 4362575901)) (node (lf 122610245001371) (lf 7674521151578461880332) (lf 122610245001371) (lf 122610245001371)) (node (lf 25636552798) (lf 972885284000301124) (lf 25636552798) (lf 25636552798))) (node (node (lf 10625756950164884652048) (lf 1026943869403299936) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821732469624815622) (lf 9150449853951027707962) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890896033) (lf 891817189890899990) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309867) (lf 8560289168072744091736) (lf 3309867) (lf 3309867))) (node (node (lf 10994520702000933650442) (lf 963880277192015900) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698504387) (lf 8412679177889687191624) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266394278) (lf 891813892027105312) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408225))) (node (node (node (lf 11611021453) (lf 105557411561483) (lf 11611021453) (lf 11611021453)) (node (lf 12349489316) (lf 1117010363385823272) (lf 12349489316) (lf 12349489316)) (node (lf 122610110881943) (lf 7674584199774221926408) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 891813892698193962) (lf 1728691) (lf 1728691))) (node (node (lf 1515657) (lf 1026926277217255488) (lf 1515657) (lf 1515657)) (node (lf 175926223011872) (lf 9150620983040286703660) (lf 175926223011872) (lf 175926223011872)) (node (lf 1843421) (lf 936849886958714892) (lf 1843421) (lf 1843421)) (node (lf 3178761) (lf 999917876880851032) (lf 3178761) (lf 3178761))) (node (node (lf 15235063971) (lf 102258474024988) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 8412679170193105797178) (lf 1646665) (lf 1646665)) (node (lf 1876195) (lf 7969930271034297679894) (lf 1876195) (lf 1876195)) (lf 3375425)) (node (node (lf 33538393350157) (lf 1117010363385823260) (lf 33538393350157) (lf 33538393350157)) (node (lf 120960239304844) (lf 1117010363385823316) (lf 120960239304844) (lf 120960239304844)) (node (lf 7047258153) (lf 8781541979780278698016) (lf 7047258153) (lf 7047258153)) (lf 3457393)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 7449468971) (lf 1035922479140667432) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 8412724223781565628506) (lf 16040845519) (lf 16040845519)) (node (lf 15973761226) (lf 936849888569327652) (lf 15973761226) (lf 15973761226))) (node (node (lf 1695919) (lf 963864887317676076) (lf 1695919) (lf 1695919)) (node (lf 12953526455) (lf 7084387488397454164012) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769431) (lf 909828288926007304) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781943) (lf 7305793455477668479024) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478020867438799962124) (lf 117656804573268) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5570617411) (lf 8412616117599299239990) (lf 5570617411) (lf 5570617411)) (node (lf 1008928926708973774) (lf 8191075027137100775446) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277079) (lf 7969903274725300846660) (lf 3277079) (lf 3277079))) (node (node (lf 56628540203047) (lf 1116987273641295900) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745161) (lf 981890277923520576) (lf 57730333745161) (lf 57730333745161)) (node (lf 127558718357668) (lf 7674638252865355120666) (lf 127558718357668) (lf 127558718357668)) (lf 3342667))) (node (node (node (lf 581639) (lf 126452897726475) (lf 581639) (lf 581639)) (node (lf 3288719401) (lf 1026922976333217832) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 101166210785318) (lf 1728595) (lf 1728595)) (node (lf 7449976913) (lf 8781442903887011250214) (lf 7449976913) (lf 7449976913))) (node (node (lf 14026940557) (lf 1008906381149601846) (lf 14026940557) (lf 14026940557)) (node (lf 105015911276715) (lf 9150449846254446313516) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885001) (lf 8191246156226359771144) (lf 16711885001) (lf 16711885001)) (node (lf 1153058410315055288) (lf 8781695110963702595632) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14966595743) (lf 1035945571099918422) (lf 14966595743) (lf 14966595743)) (node (lf 11953940559313576148996) (lf 8486511180285328752694) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 12986944728738600452128) (lf 8191147084731138834454) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326241) (lf 8781650087062056714310) (lf 3326241) (lf 3326241))) (node (node (lf 57727649128487) (lf 1026922976333217820) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035209) (lf 9150593972437638709312) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407277777063) (lf 6494001599448057430048) (lf 131407277777063) (lf 131407277777063)) (lf 3277145))) (node (node (node (lf 106507) (lf 119856096296988) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 1035937872303685672) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 7969669054559328321544) (lf 52232775721031) (lf 52232775721031)) (node (lf 974947) (lf 7969885243834116915238) (lf 974947) (lf 974947))) (node (node (lf 14429708439) (lf 900825487650652224) (lf 14429708439) (lf 14429708439)) (node (lf 106115691405471) (lf 8412679162496524402732) (lf 106115691405471) (lf 106115691405471)) (node (lf 999920078253801626) (lf 8781343810401557757964) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17248821441) (lf 936857586492899398) (lf 17248821441) (lf 17248821441))) (node (node (lf 12953329809) (lf 1117015861950873696) (lf 12953329809) (lf 12953329809)) (node (lf 118210990497987) (lf 8265042167208377647162) (lf 118210990497987) (lf 118210990497987)) (node (lf 9445746397716005191888) (lf 1044939577221775382) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522861)) (node (node (lf 11611234467) (lf 1035937872303685660) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 8412697192288196706376) (lf 14698504387) (lf 14698504387)) (node (lf 9076870067985174806694) (lf 999900283084193824) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461))) (node (node (node (lf 647199) (lf 5637472267) (lf 647199) (lf 647199)) (node (lf 1396180759362289702) (lf 1117012562409111592) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 122609976631447) (lf 828753600028393480) (lf 122609976631447) (lf 122609976631447)) (node (lf 958549) (lf 7305793452179133595690) (lf 958549) (lf 958549))) (node (node (lf 14564139145) (lf 1116998268757737479) (lf 14564139145) (lf 14564139145)) (node (lf 106115691389105) (lf 8043618185729653817398) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338135) (lf 7674737324360576057356) (lf 6510338135) (lf 6510338135)) (node (lf 3293449) (lf 1071978769453793374) (lf 3293449) (lf 3293449))) (node (node (lf 12013887651) (lf 117653515862044) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 8412697184591615311930) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007363) (lf 8560262110191096102934) (lf 15504007363) (lf 15504007363)) (lf 3506497)) (node (node (lf 90673421238059478307651596) (lf 1117012562409111580) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449747535) (lf 1117012562409111636) (lf 7449747535) (lf 7449747535)) (node (lf 8121032745) (lf 8781587015776552484896) (lf 8121032745) (lf 8121032745)) (lf 3391859)))) (node (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 12819243183) (lf 900819985864507432) (lf 12819243183) (lf 12819243183)) (node (lf 6510223439) (lf 9150612001129799385178) (lf 6510223439) (lf 6510223439)) (node (lf 130857051963562) (lf 7674737337554715590692) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 2214731789) (lf 1008900880973791243) (lf 2214731789) (lf 2214731789)) (node (lf 136902151184567) (lf 8043618180232095678508) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 1044936277747367944) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496543863466164312) (lf 7453376415266868084784) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478164998020038606860) (lf 125351037141003) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14161584323) (lf 1008906378532257846) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926440472734) (lf 7305649325995941199894) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277083) (lf 8191327254005001420868) (lf 3277083) (lf 3277083))) (node (node (lf 88859811120685952352403462) (lf 100061195714588) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 1116998268757901376) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029942616103) (lf 891813891624452122) (lf 61029942616103) (lf 61029942616103)) (lf 3260753))) (node (node (node (lf 1630343) (lf 9328459804) (lf 1630343) (lf 1630343)) (node (lf 4362477613) (lf 105558753935400) (lf 4362477613) (lf 4362477613)) (node (lf 14698602707) (lf 104465416757296) (lf 14698602707) (lf 14698602707)) (node (lf 7449747505) (lf 909828290939273254) (lf 7449747505) (lf 7449747505))) (node (node (lf 11879587985) (lf 1116992772206690358) (lf 11879587985) (lf 11879587985)) (node (lf 104466155454634) (lf 8265042159511796252716) (lf 104466155454634) (lf 104466155454634)) (node (lf 12765570287955625001034) (lf 8191291192222633558024) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 893021) (lf 114361961480272) (lf 893021) (lf 893021))) (node (node (lf 12819095703) (lf 1117010363385823243) (lf 12819095703) (lf 12819095703)) (node (lf 15369543875) (lf 9150620988537844842550) (lf 15369543875) (lf 15369543875)) (node (lf 123710025212113) (lf 882806692101259286) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211559) (lf 8781587038866296668234) (lf 3211559) (lf 3211559))) (node (node (lf 57727112224777) (lf 105558753935388) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 963880277192114248) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407143526599) (lf 8781397864592202580000) (lf 131407143526599) (lf 131407143526599)) (lf 3440987))) (node (node (node (lf 1155211) (lf 126452897726492) (lf 1155211) (lf 1155211)) (node (lf 1466531) (lf 123151745450024) (lf 1466531) (lf 1466531)) (node (lf 47834326425623) (lf 7305631303900850290696) (lf 47834326425623) (lf 47834326425623)) (node (lf 811059) (lf 8781587019075087368230) (lf 811059) (lf 811059))) (node (node (lf 1237129) (lf 105558753935371) (lf 1237129) (lf 1237129)) (node (lf 105015911309471) (lf 8412697176895033917484) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321755) (lf 828753600296828940) (lf 6510321755) (lf 6510321755)) (node (lf 3195139) (lf 1071965575314260038) (lf 3195139) (lf 3195139))) (node (node (lf 1008911880453079184) (lf 1117018060974129252) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 118211393151171) (lf 963872580610719802) (lf 118211393151171) (lf 118211393151171)) (node (lf 9445746397715736690848) (lf 7969876227838769135638) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3424567)) (node (node (lf 12550758563) (lf 123151745450012) (lf 12550758563) (lf 12550758563)) (node (lf 14832722117) (lf 8486511190180933402696) (lf 14832722117) (lf 14832722117)) (node (lf 57731273498665) (lf 972881983854805024) (lf 57731273498665) (lf 57731273498665)) (lf 3506533))) (node (node (node (lf 1187975) (lf 123151745089547) (lf 1187975) (lf 1187975)) (node (lf 105015777091735) (lf 1035953265466703912) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068439) (lf 8560036922513145774088) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147479) (lf 8560199070791429079082) (lf 8121147479) (lf 8121147479))) (node (node (lf 32437539397651) (lf 963880277192015879) (lf 32437539397651) (lf 32437539397651)) (node (lf 141300197695649) (lf 9150422830154240180278) (lf 141300197695649) (lf 141300197695649)) (node (lf 6376087639) (lf 8191327223218675843084) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 999907981678854214) (lf 3244301) (lf 3244301))) (node (node (lf 55528357437477) (lf 126450682626076) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745223) (lf 8486511182484352008250) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 6493974574551758274586) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 97318390292621) (lf 1035953265466703900) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1035953265466703956) (lf 6375989319) (lf 6375989319)) (node (lf 128108608659657) (lf 6494001601647080685604) (lf 128108608659657) (lf 128108608659657)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 286725) (lf 286725)) (node (lf 95119165653132) (lf 864785690750451752) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966989007) (lf 9150566962934502342742) (lf 14966989007) (lf 14966989007)) (node (lf 128108541542600) (lf 828759099465662500) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433739) (lf 136348502523944) (lf 1433739) (lf 1433739)) (node (lf 135802505322663) (lf 819749695819005996) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061472918) (lf 7674638242969750470664) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798679) (lf 936849889374634032) (lf 7986798679) (lf 7986798679))) (node (node (lf 119857371897994) (lf 1026930675263766600) (lf 119857371897994) (lf 119857371897994)) (node (lf 1153027620231053472) (lf 8412580088802280210486) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 105784551419033653416149022) (lf 7674539171474529533974) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244303) (lf 999917877283504216) (lf 3244303) (lf 3244303))) (node (node (lf 15369281699) (lf 900814488306286620) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 7896107289032050409536) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474425541) (lf 828753601236353050) (lf 128108474425541) (lf 128108474425541)) (lf 3227975))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 12819226791) (lf 1116992771199516712) (lf 12819226791) (lf 12819226791)) (node (lf 15101206735) (lf 9150621013826612281444) (lf 15101206735) (lf 15101206735)) (node (lf 909415) (lf 828759099599880230) (lf 909415) (lf 909415))) (node (node (lf 5435957257) (lf 1116987273641295883) (lf 5435957257) (lf 5435957257)) (node (lf 16711688377) (lf 7379562415175108132908) (lf 16711688377) (lf 16711688377)) (node (lf 15101272279) (lf 7674728314962298044424) (lf 15101272279) (lf 15101272279)) (node (lf 141303956299993) (lf 8781541988576371720240) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 6375612447) (lf 136348770959444) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 8412679167994082541622) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 7969741119849947774998) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473693) (lf 7969930297422576746566) (lf 3473693) (lf 3473693))) (node (node (lf 1035923583015338118) (lf 1116992771199516700) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147913) (lf 9150548936441364922432) (lf 128106595147913) (lf 128106595147913)) (node (lf 108203214755541699262988326) (lf 1044936278955327514) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473749))) (node (node (node (lf 9740205138888510980100) (lf 102258473926667) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 106114751783085) (lf 1035933474257109032) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400632900) (lf 130854232694894) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657385143260479568) (lf 1071957877524906022) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 47830836371475) (lf 981886979388424203) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094124077) (lf 981879282807242796) (lf 4094124077) (lf 4094124077)) (node (lf 122610379350171) (lf 8781623031379431981064) (lf 122610379350171) (lf 122610379350171)) (node (lf 2097372) (lf 891820490707484740) (lf 2097372) (lf 2097372))) (node (node (lf 35736342732817) (lf 1117012563415990362) (lf 35736342732817) (lf 35736342732817)) (node (lf 56630687899719) (lf 8265006138411358617658) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025113761) (lf 999900282413105174) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457321) (lf 8781623070961850581072) (lf 3457321) (lf 3457321))) (node (node (lf 1400875) (lf 1035933474257109020) (lf 1400875) (lf 1400875)) (node (lf 12175256455500754599946) (lf 1117002666804412488) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407143297191) (lf 8781442900588476366880) (lf 131407143297191) (lf 131407143297191)) (lf 3244383))) (node (node (node (lf 80999653353768227677749252) (lf 136348770959388) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515699) (lf 1008923970718318632) (lf 1515699) (lf 1515699)) (node (lf 103367511432038389123694614) (lf 828752500516749320) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023603) (lf 828759099868315690) (lf 2023603) (lf 2023603))) (node (node (lf 1319049) (lf 981890277923356683) (lf 1319049) (lf 1319049)) (node (lf 860289795624386718) (lf 9150593961442522431532) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241820701) (lf 104465953816588) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 999913478834339920) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 1117019160754192486) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 1116994970223018042) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778806307) (lf 8191246163922941165590) (lf 6778806307) (lf 6778806307)) (lf 3506491)) (node (node (lf 24741897609229) (lf 1008923970718318620) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362766885004) (lf 1008923970718318676) (lf 114362766885004) (lf 114362766885004)) (node (lf 66527500754985) (lf 8191237162221244547104) (lf 66527500754985) (lf 66527500754985)) (lf 3375473)))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 3288719399) (lf 981879282806915112) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 8486529212276024311894) (lf 16040714443) (lf 16040714443)) (node (lf 16040878251) (lf 8560081973902582349860) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695879) (lf 900814492534374444) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925142) (lf 8412535047308448284716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 104465953783816) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130775) (lf 1071957878195994672) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537319477275) (lf 1035937874786959432) (lf 33537319477275) (lf 33537319477275)) (node (lf 5033730115) (lf 7896107283534492270646) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162911) (lf 7305631311597431685142) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162391) (lf 7969885260326791331908) (lf 3162391) (lf 3162391))) (node (node (lf 30239321546787) (lf 1008900880973791260) (lf 30239321546787) (lf 30239321546787)) (node (lf 57730333810761) (lf 8486403099391829803072) (lf 57730333810761) (lf 57730333810761)) (node (lf 127558718603428) (lf 7969759136447480545306) (lf 127558718603428) (lf 127558718603428)) (lf 3162443))) (node (node (node (lf 73735) (lf 109960223064075) (lf 73735) (lf 73735)) (node (lf 26941189365801) (lf 963872580610506792) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101206673) (lf 972852294155173896) (lf 15101206673) (lf 15101206673)) (node (lf 16040911023) (lf 7969786164642314584102) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 900819990092513334) (lf 9731940489) (lf 9731940489)) (node (lf 1414163272302936090) (lf 8265006130714777223212) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 136904298930377) (lf 8781532959386884407304) (lf 136904298930377) (lf 136904298930377)) (node (lf 136904835801273) (lf 8560262124484747264048) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805829787) (lf 1008923973604081750) (lf 10805829787) (lf 10805829787)) (node (lf 55531042054213) (lf 8486484158687564480566) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 7305703369191469744150) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 8560262136579375169606) (lf 3211553) (lf 3211553))) (node (node (lf 22542605918217) (lf 963872580610506780) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 9150566950839874437184) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608643239) (lf 8781541976481743814682) (lf 128108608643239) (lf 128108608643239)) (lf 3424599))) (node (node (node (lf 13490069641) (lf 117656804573212) (lf 13490069641) (lf 13490069641)) (node (lf 97318457409680) (lf 981894675969933352) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308438262711230532) (lf 6493929528659879837704) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1657384043480219696) (lf 7305793449980110340134) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10256777044239291965446) (lf 1026922976333217803) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094009373) (lf 1116987273641623596) (lf 4094009373) (lf 4094009373)) (node (lf 120410684874907) (lf 7969669056758351577100) (lf 120410684874907) (lf 120410684874907)) (node (lf 25636487262) (lf 999906881764573252) (lf 25636487262) (lf 25636487262))) (node (node (lf 10625756967207516225552) (lf 1026943867054456843) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768226848774) (lf 900822185693216826) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141302345441489) (lf 936853186164686870) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391789) (lf 8781695132953935151192) (lf 3391789) (lf 3391789))) (node (node (lf 102816082665643) (lf 981894675969933340) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663171) (lf 8486466154184659615816) (lf 1663171) (lf 1663171)) (node (lf 8781695141208057757862) (lf 909828290536620064) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440993))) (node (node (node (lf 94567664820362) (lf 109960223064104) (lf 94567664820362) (lf 94567664820362)) (node (lf 1499191) (lf 1008926169741606952) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 7969732104954111623176) (lf 135804250415303) (lf 135804250415303)) (node (lf 135255098540210) (lf 972878685991010346) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1777801) (lf 1026926274868150283) (lf 1777801) (lf 1777801)) (node (lf 1441187618913386528) (lf 7084387493895012302902) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1826911) (lf 972878683977744396) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 1044953873154637912) (lf 3211529) (lf 3211529))) (node (node (lf 11476983971) (lf 105557411561500) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 8486466146488078221370) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789635) (lf 8191291199919214952470) (lf 15369789635) (lf 15369789635)) (lf 3408193)) (node (node (lf 90671650296583557193433100) (lf 1008926169741606940) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436465227) (lf 1008926169741606996) (lf 5436465227) (lf 5436465227)) (node (lf 66527500738601) (lf 8781559994178788212768) (lf 66527500738601) (lf 66527500738601)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468967) (lf 1116987273641295912) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 8486511200076538052698) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15973761194) (lf 999900283352629284) (lf 15973761194) (lf 15973761194))) (node (node (lf 7600842271574581133446) (lf 963864884028997643) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1515703) (lf 7379535393577343860780) (lf 1515703) (lf 1515703)) (node (lf 66526426882121) (lf 936849886690279432) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577650871) (lf 7674728336952530599984) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164982626875817996) (lf 117657073008724) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 6644359235) (lf 8486403093894271664182) (lf 6644359235) (lf 6644359235)) (node (lf 8265145767599913156766) (lf 8781370837496880168982) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293463) (lf 7969930296323065118788) (lf 3293463) (lf 3293463))) (node (node (lf 88858040197222780681601030) (lf 837769590141796380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455614661) (lf 1008911876090396736) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 7969786158045244817434) (lf 1892455) (lf 1892455)) (lf 3178833))) (node (node (node (lf 1122439) (lf 136348502523915) (lf 1122439) (lf 1122439)) (node (lf 4362477615) (lf 1035930175722176552) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 1044926380867649574) (lf 5839167571) (lf 5839167571)) (node (lf 7449976881) (lf 104465954029606) (lf 7449976881) (lf 7449976881))) (node (node (lf 10805715081) (lf 1008906378532012043) (lf 10805715081) (lf 10805715081)) (node (lf 105015911276699) (lf 900814489111822380) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454570696) (lf 8560181037701221892104) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531562716496056) (lf 107764891713604) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10671579287) (lf 1035945568885194763) (lf 10671579287) (lf 10671579287)) (node (lf 11953940565910847266820) (lf 9150593966940080570422) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 12986944728738332016672) (lf 8560081966206000955414) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195173) (lf 8781695123058330501190) (lf 3195173) (lf 3195173))) (node (node (lf 57727112241161) (lf 1035930175722176540) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 8486529200181396406336) (lf 128107668906121) (lf 128107668906121)) (node (lf 135805324288199) (lf 828753601639006240) (lf 135805324288199) (lf 135805324288199)) (lf 3342681))) (node (node (node (lf 221195) (lf 123154362794012) (lf 221195) (lf 221195)) (node (lf 3691405347) (lf 1117002666804314152) (lf 3691405347) (lf 3691405347)) (node (lf 52232775720983) (lf 8191029983444245594120) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 8191246172719034187814) (lf 974931) (lf 974931))) (node (node (lf 14429905047) (lf 900825487919087680) (lf 14429905047) (lf 14429905047)) (node (lf 106115691372719) (lf 8486466138791496826924) (lf 106115691372719) (lf 106115691372719)) (node (lf 990912328639266970) (lf 7674566187574735667212) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 141303889002688) (lf 972886383511928902) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 15100813457) (lf 1117015860944044043) (lf 15100813457) (lf 15100813457)) (node (lf 127007083520195) (lf 8412616119798322495546) (lf 127007083520195) (lf 127007083520195)) (node (lf 8302034753247350751392) (lf 1071961174986047510) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3309873)) (node (node (lf 12550774955) (lf 1117002666804314140) (lf 12550774955) (lf 12550774955)) (node (lf 14027415749) (lf 8486484168583169130568) (lf 14027415749) (lf 14027415749)) (node (lf 1908841) (lf 1044936279357980704) (lf 1908841) (lf 1908841)) (lf 3391845))) (node (node (node (lf 647215) (lf 117656804573224) (lf 647215) (lf 647215)) (node (lf 1396180759362289686) (lf 1026943867054456872) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 118211661586583) (lf 7305658325498614562824) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 7674737340853250474026) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320429704) (lf 1116998269764829248) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691323553) (lf 8264979114614571089974) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690001951) (lf 8781541968785162420236) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326217) (lf 1071984267011932264) (lf 3326217) (lf 3326217))) (node (node (lf 15235113123) (lf 119852807553052) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 8486484160886587736122) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007331) (lf 8781623039076013375510) (lf 15504007331) (lf 15504007331)) (lf 3522881)) (node (node (lf 90673421238057828838834188) (lf 1026943867054456860) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302214727) (lf 1026943867054456916) (lf 5302214727) (lf 5302214727)) (node (lf 7047028777) (lf 8191327234213792120864) (lf 7047028777) (lf 7047028777)) (lf 3424627)))) (node (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (node (lf 16040468655) (lf 981884780365135912) (lf 16040468655) (lf 16040468655)) (node (lf 6510223433) (lf 9150621008329054142554) (lf 6510223433) (lf 6510223433)) (node (lf 893029) (lf 7969885242734605287460) (lf 893029) (lf 893029))) (node (node (lf 3288473613) (lf 1026915279751708683) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 8264979109117012951084) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769417) (lf 891817188951375880) (lf 66526963769417) (lf 66526963769417)) (node (lf 1693419988264583272) (lf 7674737344151785357360) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10478164998020239958028) (lf 126452897726548) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 15235326147) (lf 1026920777310175286) (lf 15235326147) (lf 15235326147)) (node (lf 1004422578034032798) (lf 7969732112650693017622) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326235) (lf 8560262135479863541828) (lf 3326235) (lf 3326235))) (node (node (lf 100617059360931) (lf 963870381587218460) (lf 100617059360931) (lf 100617059360931)) (node (lf 119311039013063) (lf 8043744292016778559552) (lf 119311039013063) (lf 119311039013063)) (node (lf 57731273252903) (lf 909828290133966874) (lf 57731273252903) (lf 57731273252903)) (lf 3342673))) (node (node (node (lf 1122313) (lf 94560953008139) (lf 1122313) (lf 1122313)) (node (lf 4362477609) (lf 963875879145439272) (lf 4362477609) (lf 4362477609)) (node (lf 14430134467) (lf 999895882152001584) (lf 14430134467) (lf 14430134467)) (node (lf 7315726417) (lf 936849888703545382) (lf 7315726417) (lf 7315726417))) (node (node (lf 14027071633) (lf 1116992771199516683) (lf 14027071633) (lf 14027071633)) (node (lf 104466155454618) (lf 8412616112101741101100) (lf 104466155454618) (lf 104466155454618)) (node (lf 12765570287955625000986) (lf 8560226073697495678984) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 892989) (lf 118760007991384) (lf 892989) (lf 892989))) (node (node (lf 14966579351) (lf 1008926172358901850) (lf 14966579351) (lf 14966579351)) (node (lf 15369576645) (lf 7379562422871689527354) (lf 15369576645) (lf 15369576645)) (node (lf 123710025179345) (lf 891813891356016662) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227943) (lf 8781623067663315697738) (lf 3227943) (lf 3227943))) (node (node (lf 57727649128457) (lf 963875879145439260) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262138234951729288) (lf 981894675970031688) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131407143526567) (lf 828759099197227040) (lf 131407143526567) (lf 131407143526567)) (lf 3473755))) (node (node (node (lf 1269899) (lf 126450682527755) (lf 1269899) (lf 1269899)) (node (lf 12550856883) (lf 125351037141032) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 7674566185375712411656) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 8191327237512327004198) (lf 679987) (lf 679987))) (node (node (lf 1515671) (lf 105562445086784) (lf 1515671) (lf 1515671)) (node (lf 864796144299327662) (lf 8486484153190006341676) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6241869909) (lf 828755799320117260) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 936859785516154954) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 1117018059967332363) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 981886979388637242) (lf 127008023044291) (lf 127008023044291)) (node (lf 9445746396616225063072) (lf 8781532967083465801750) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3522871)) (node (node (lf 6862972516324592599178) (lf 125351037141020) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13624713357) (lf 9150593976835685220424) (lf 13624713357) (lf 13624713357)) (node (lf 8121032807) (lf 999903581619077152) (lf 8121032807) (lf 8121032807)) (lf 3359079))) (node (node (node (lf 1302673) (lf 125353386082344) (lf 1302673) (lf 1302673)) (node (lf 135802102669479) (lf 1117018059967332392) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 828759097586614280) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 7969930282029413957674) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738724379) (lf 963880280480464968) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197630113) (lf 7379562420672666271798) (lf 141300197630113) (lf 141300197630113)) (node (lf 6376087631) (lf 8560262104693537964044) (lf 6376087631) (lf 6376087631)) (node (lf 3260685) (lf 1044943977952641094) (lf 3260685) (lf 3260685))) (node (node (lf 10773096719422698307588) (lf 136347495235612) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 48933166964745) (lf 9150593969139103825978) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731139018789) (lf 828750302701420570) (lf 57731139018789) (lf 57731139018789)) (lf 3227973)) (node (node (lf 95119232770189) (lf 1117018059967332380) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1117018059967332436) (lf 7449731143) (lf 7449731143)) (node (lf 136904835915977) (lf 828753601907441700) (lf 136904835915977) (lf 136904835915977)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p36329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x433e362830295b72b6c866c4f515a1432e06e82908f2b1dac3ca471b901a1c6a864c055013e07ac0148066a18f14bc21141318262025a862c1670315430e06a8484a1830d6c2424051806e014285fc4110ba91c262f08fdc80f31c2403c50bd8962157a85dc0c1080a025a85cc0c1216f101c04b46e18dc201aa85ac21f04a142ce3c186eca1631de43bb82f28e0b01e43c88704a15f19c417050ad8f0a1e464078790a157018410c8096a15300bc854504180f2410406650a9808e00241a450a7850a0b9a852c7970845428e1c38422a0ab41540a750a190461b2284fc08304a14276011806aa1330fbc01783132131426e017909986f60d2a386c70d00f1425e01780cca12b1bc43cd47038e0601e2811d02303311fd640a87f50cc1411601781af004a0112816c0a30366083c38b4741852e0a3a38bc02f0e2e1f2c3a081970022001c8164717805e1bd438b9044a06301e4818814ea06b01fc04882508ffb005c03c90350db91d363e5874c8eff1ff43bf478d8ed61e32370c6e100f1424e38280789f1f01e42118f8f0e05424683b82f2a11f41540a5508d8de21bf2845c4dd087613c425f501980764062844c21d05c5072602c81c8a10f41b4842c1c10e8e201a836c67120d9420e165823905e5420616282ea8ec720543b1507f852a0a3a83ec79f0ed61c0283dc0b30402092a037c05d01660804037507982b2157a83bc8030ee141d610d81a4a0e71a7c838c6c31002205440947478fde1d1a373c6e70f51406610d9018a0df3f54299506d8cf21a7a835c2a104d941a641187bb902a1eea7fdc23f05d5200e40288028e171c2c03c47b18f621f4c41447a3902a1e8a3b0c2eb1ff61d82833c68309ea1b32832c13905cd418e2ed8f76a0c34174184505f84aa0ab282ec0b12079416e057903ca0b301fc042806e8e93072c03c90350e91415e0b185a103391cfe3fe873ea0ab1cc4378c7fd0de10346018807920820342829c8210ec1414604982e68df7203c37d4f7b8cc21b0c7bd87f2a09f1b3440fc6c31ef6207a375c6eb103e1b32826cf630fa9409e2c18661204e1f52824c0590066058c82481cb207f1cf439dc80f0e911b86381880d0df11b6e39d87410db61b84376878b207d1c1e3838078a07f40fc024504b80f20d2c38387878ffa1e1a824c1630331411e06186dea08b011400280caa087410403c46df8dbe01e2389c7fd0e25410638987fd0e0d1b7e36f87088eaf1b843ab503f80120d2a81ec05d00dd1c3e406870ea07700c401280a32043011438ec07920421bb238ac7e50e391b7e36f8715019540a6814873aa07304a40655037901a1cea3c1c80d0f0540d64078704a0671cb40a65031a0421cb2817c2e7043a0c22816c0cb008a40ae3879029901a1bb2813c8210fe540963708740a0471d0403c86e10e1540864068702a03f01fc80ec08105cd406e01d82272033059c0d2501785321aca80ac03b044e059c0d347ed8c921b9637287ec9ed319e43658f650d39042e02f810a85c319e47b442df85c2024416f475f81260b8a374c6e90ebd404e0b881730cdd40462ff86b08dcf1b9c404500f81ae0a42806c0ff0231402e33c86cc8dc7200c371877105d54026343834708c5401e0a08ff305c53fbe36185351fde204a802c69105321ad2801c6910da60a7435a50018eea0bb27ffc6c105d93ff67d780209ff71bac3b64ff98a6619d421b87cf0f4a11227fbc16903153fd634286cc8eb320843ac4ff3812a14727f8c14105c93fbe40a87cc8d4319c43504fed89d61b1a7f5c68f095a3fa63698fe785461ad23fbc7f70cc11e9640287a49fcb1f043e987668f7320843dc4fe38dc61d7413b4fe18f421eb641087ac9fbf13ac1e883e49fbb1b247edc6471fb3207c41087e69faf14c47eac803100a1f3a7e9c675091e10dc2234fd182d605a41614fcd9f9a32ec1bc8cb29f9f1b4435c4fcd9f8e32fc1be8cb09f971b443064fc980fe020c28d4fc7871e0ddc65b4fc5807a0d9434983629f870024002800107e20ddc22d8349019a3f063c48fbf8fca1c527dec03d08163eee1b28fb98b5a16dc3374fb784b609b27dac089011e00827d9c61f0ce616147d8c6c30fb2201440b4faf82d605b433744818d26120401e840b06c93eb601e840b06c53eae20a80969f5313b41f44fa78da61ae27d2c68d0d6d3e8e18e831f1f4309a433747c5901a1f127cfc4ed07d93e7603e808b02b93e6e01b83b500a13e6620384329f2f02440ae4f958c1a181c346866e9f2700dc05c80509f2300dc1d880509f1f20343cb4f8d830600827c5c21f0c61121e2438665090115362a9854d0d8d14f62a2853d0d8d3e26203843300fe146a28cc405007a0e5c18c83648a2b146404985149f0b10147c24f87806e02ec1d680509f0b0e8c2194f83887e19b47bf826c9f031b0c1758813102a1dba7bfc18700413df636187b91ef720844084f7982de077a7bbc6710d3e160c7bac8010faf20543eb4f7383e21b0c3a887ef10313dc627686c69edf19b4332813702720a3a7b6c4dd097d10a62148431012d3dae33886790ba217542eb86251ed31a7c7b3c6cb1ecb1ffc7b1c821103d3d86368829f1ebf12cc35a4f5d8cd219942e885cb045206927adc6710cfe1a827acc621047a193a7abc2551eab0b141554f53887612f27a8c23d0c4207c234ec6710d39) (ReplayFast.packedGroup 6 0x13f426251c58c2a470e31286caa37713ac33c856d07a213448dd8614a38306242c751bf81ae1a5c24451bd8d2e0a3a8ddc62509de1b2208bc11723232484273885ea31f13bc805411780ae015408b86bf2322463a8d7c69701ae0a3a8c8c72100ae46444a2805b2375045e08b8953235e217c16690d711e546ee3dc9169124146468c8811712a613a48d786c70daa23cc166885ea373075c16151af8ce2205c39491aca343468422451918cf2464421a843d124224dc24884490f421ea47b188090d3a18cc3655191822e254c27491af0cf213bc8c891b790461b328dac56d0c29464635f805700aa464208bc92109361f3c08b8921093646ac8cf89450a6246ce27791b189d646be1e884d0a35b015c02a918ea357467c4a28435087a112449b91a98f4613d48d3c7cd0a6146967ea86a0a34715c40104117822e24828cdc4f30981045e8cd8116a3431ea440486a0a33f015c02d916908721ef48cec7a50891466e29591998936465e33c86a1232b19e48c9c6eb0ffd4646391918f823a217a8c6c6790d41462e11182e2822f126c33c811710021a8208bc05700aa1c8c08b885e8f9f1f343e787a32313200c22486570d41461e2b8856f0041046e272811aa30b106429851838cca13428b4c4df22d1460633e86a122ff41dc176517d847a07d28bdc1d70c2d45e6838869ca2ef075c15e5175859e22848b9c1d722e3096c15e411b80ae01541668149023545be84587bd22db200c350516b8daa1b1a159c255056545a621c84c2a0cb088c15c9064a2cf01748b2c0b1012d458e27584d6a2070c641cc836280cf052c88180669b5336a409491629b5334140968da8a22f02fc88b51638256354a8b0c6fb0f09457e1a590b30091457601380a5037e0e34024515b8ae6185289bc09f226d456604f802b0dc1455e0138375069645568598046a2a74544750838b1d2945461ba837f1d31453e288843d09a1453609b8104a297132c0835149896215762ae86c50aad451e03391030299451612d8104a2873e9c7e7815ca28302e47c8513f887a13a428484d0a27b04bc082513b863211ec87c5139814244de015806a876f0edc028454f8a9e1b1a89ac1410a39436e2bd90da8b7b16f42e1866ea26712e428f5131864a0c8c337512f880a0d92896c439097940a60b090452052065a895c25904d944a60608250a24f0e6c1b2512587e61c0a891c023223d448601c813d012d447e0868068a23b15b42c6511b843e093a098c0390261446687a8046a22f151c0ae511585ca444e12f82c2a2230b5404b50b9843a050485c510f82823eaa886c631221715cc30d5109861a0d22883c14d220b01a4881c6fb0e5d44067e38340a1ff105487350fd85120a0c3374fab84563eaa87dc56d0c35425684a8422a1f310441b150f78b1219ba87ac6ef0df601a2879c023008943c62028362a1df14bc0a650ed810201fc17150eba0a62042874cfaf031540ce3819032a1cf08ac31850e586320daa871c25b0585438623b8820a1bf1bc402450dd88260c641b250bb861a0d2a851c54d02b9427630f9022a1371ddc36150978c3e1e3a82bc22b05c5412618c839b068140ee2c583408cc309d43748660a05b0c641a050238d863f363bb82ec9f8f0c7c18e866e9f7b04ac3814fbb84560b92149c62103ed0a2e145866705251b8602a86e09ea300cc8114821807a3eea36dc0350db52076092903a89031204241481b86423ef240cc0a72145205601a90569027175c7e6480f807a42ea406c125212d2016092902c8fef0fc484d47ef80aa42723f2c21320911f8e1c88fc6809300bc0244045805e0112025c02f0095011e0178046809b00bc02641978066065a035c05500d5072e02c81ca8203015c080434d806a0d321a5c0350695019e02a8066878b016c1e24349806a0d221a8c03506a10d3e01a834e833700cc0cd419d806606720ccc0330331033601880cc819f00c406740cb8062032a034c05500d1112e33a844a889f19d4227444d8cea1132224c6750891073602c81cc878f016c1e3469f8ce21a7a351c6710d45111e33a84468fc30b2c7a845858ce616122c0c6730b01160e33985828fbf20143fb47d9900a1f823d7c8050f5d1d76402875c8e8b20143a247d3900a1f623c7c81510251d3e40a874e8e4720543914703901a1c0a36cc80d0db11de6406878e8eef1de43bb47698ef21da23aac7790ea91cae3bc872a8fa31f4c3e847c18fa61f023d4c7d30f511ca63e987288fb71fbc3f147cb8fde1f6a36ec8210db91ede41087de8ed71dac3db479f8ed61e7a3c0c76b0f011ce63e587388f931f943e447b58fca1ed2399c7e50e65005e40780168efb203c3be4737901e1cda361c81d0d85205e40d86c29027204c361481190221b0a3fdc8190d851fe640b86c28cc31fec33047f38ff2198236ec7f30cc1005e36e80168db31b6400b508f814600bc8475039818600c481c5075807641d27c2c0bb1f09069601d81a4835300ec0d441a78076069a0d5c03b0355077e03081de9ef301847bc4365807a0d9206cc03901b1041e02f8106820b017c082410980be04221b3c03d06cd0da601e836886c700f41b14fad86423eb27cdc0bb1f35423e8478044a1b715e401047518fde1d4286cc4a90d1e1ac286bc6d51ee10dae01e836aa1ab07ac0bf50d38a361474868c43d09ad)) (q (ReplayFast.packedGroup 6 0x372290bc22102de069a90ac21b2419484e32a865b08c548460ba81770cdd483e02c820d0e1548360b381a6a417150c28e51278632449a904c0c32081481e02d83f90e0548160df8e44a40714a42978cbc9bcf06bc0b0817e9bcb3794293852f1bcd379678e852b1bc9480609c91ff857204128fec6810d9547ee0998096a3f302f409a8096a3ef104c1b451f5843207ec8f9c16903bd47c630f8b4a9eeb17a42c28f750d3d47be16582eca3db10fc23c83250cdd478601c91e0a3b3476404b805f058547ae165823d1f0147a632491e78dca201a8aad1550691479683484bea3c712843b586f6a3c300f424351df89760f1a8eec21d05c9476e3e88816a3b301841118096a3af089c0d251d5856e0b7a8e7c0170ddd41060189040a35b15d48cfc6950cdd464e124806d040946461ff859b069545d60418050a08704dc06c502788d63fe620883689ccb102c8cf4253824a410c067424d84a602041264b6d85a2097c15e4b63a3263d6a57dc21d05cd28be20a8f8a92cb189c2f1864892a7123475f490d8d82286427a87a10fab3d8c36446bb89663f3a2d3c4ed0ab1044608886910d1e1a3433b8667054a09b40bd85a70faa0b1416482c7137a26644df898504aa10dc0c4896f0d7627123eac2df054a24343ea89a9132e0b2c4c1818312da06a40c98e368fab05ec15286bf059a0b3c5778b47152a12cc7e781890bae28a44b28b488f6f1f543db86270b49243647986c10a4224341668b430d8228643d08f6309ea0b347fa8aee91e726b41668b40906b1b042468ff88b4f199c152826d02221a3c3608835059e0b242d388f312a6214454d49538d1e0444152866704da1b4c41a82cf0592169c479852102f61a443608189145e0c24181815102aa44f4075914305ce175c043808d012a3e3428e88510d1e1afc33b866516da2d2c3ea8f630d9a13cc4a98b68945f1afc1168937145e2db42ee8afb1697158c2c14afb8d7e1f5c3f486270c91286621b848d089123ce0bd86bf16ba2a640c48a2d16c617742b185830faa3d8c83345a7906a0b241678667054a09b40bd81110d221afc33b8afb0312169c5168b4b16c5169e33b869102220a94333826d02f620d416482cf15f6062450c868d030606a434785a716d605644794a198d7e286457c8b4b8bba158c2c187d51ec6189c3654afb8da62a7c0ac89e9860a0c2410e82e70fbb01fc12745a7886e05ec15286c10d7e060c0c481a911e605645198b7b032617742b185830faa1f747b187b70f521b342d38455089123ce3698305061208741738093028204f487388f31466064c4cfc6271c8d20d63698667054a09b40bd81110d221a3c34686c10d7e19dc41a8305061208741738093028204f4479890d058e267c4f489dd1346263c21b8255031225e44fb86bb8bc61aea4f4c937133a13d44b9901b21ce064c3138e64933f05ec4cf898b031225d44f485e312cb064c2b186270b0616944adc7b70fa924de3608850921b26bc4d68851136523ce2598fcf11e61572428c437121920d615281110d1e1b040a1815902a2055489e80eb2286175c41a89af135a24dc4d948358cce0a94136817b0d1e1afc163883513b226244ee818920ce277c41185630fae160a41ac2c70cce0a94136817b0d221a3c35f86770cca20d44278851133e262c7c68255031227a42b186bb0b0610e43ea89e51ec61b34277895387aa136241ac953106a268a4a9c437058e05ec12a88350d76263c0c489f68d771afc35d8563204d20d6360893682231a44347868d0d82199c08882c505920b1c152826d1326271c4f589e10da620d40a1815913f224de24684f520ce14cc430c7d1105120d642e8861060a0c2410e82e70126439c41a490d891a419c22487a5104904463468b6502221a3c5b784370d222bec36084490f423d8c4868ff492430a94182490d8d1e2dbc27e84f516ee2df4468c4e9239904464db811117061a3c5b7869109160b345a586d305461ae44688b7d16ca0564247830506122d6410e82e7028204f48a488f39f3603da088c6670d362d9424d8b7d136e0b341678b4b15460a840ac86d504da0c240c4806f146e18142fa8cf30222375a468c8d11706126c5b248d18d1e2dbc2468b6491431b4c363485f887a134a41ac1fb1f1a15e430b4117906a045c39488d0822f46444908675022e20d440b41179052228448681170c3e472c4ad4117822e2594300885e91a346448d648a1822e25944a9811712ca12b4833893690bf187c4ad483590be045c4b2883500a60b3416782c911e6228446882a322ea096c0eb826d05aa0b0c0c18021020e15e41ea861aa39715b48d5c33f0b19254e25989529f43088c1724cf9858a0aba4a2c4150c61243608b8965121a251467c86d112a6107c49084e3093246ac8e587cd0f4611242278437065e24dc4ad856d0d1e3e842c951cb822e259467c86d112a62484271890d0932107c36988f30a72052442f519f86420d9267cc90d0d8e472c4904945924224348e7895309c612648cf8cf907a225128e7d1cb239d3ce63fd86e50c9d33e602d805519f20f8c20f8f38a3a719ac2c951d18f52205a8e7c11712ca473636886c6a397472c2768952a397015c02d91cb22d247328e5d1cb239b13ac4a251cb8f761f3424c84db09e6107c29851c987a244fa8e3c7a30fae160432d8446898b) (q (ReplayFast.packedGroup 6 0x4aee2cb860aa56f42b41e3520986260f1a799c1292411351e04581068fe700dc02a805b18920f7c64a47a79a8e4b643d38f330d5e1fcc95b836d011a01f401e803b006e006495d8c931c764b741a092f304a24a1295dc36d011a01f401d803700320dec1b78c7519220d04979858b04a24aea95bc6af10f623a4046807d007a00dc128823f18fe0dec7425265a5ba324a664d1cf008d1fce96c87a71e664bd497b84b510de12b447f868b11f610dc33a89050d5e235466486a91a8e0234045807d007a00ec01c8251047e389c69492b704e21fcc3038e810ac23eec2ea525f807a00dc64983791939457e2718532802b0054003915e9e671e9c96c808f011a022c15292cb05ca12b428e8ec09993138c92f47a785461b4c96c8d470f4e1acc34692df1992499479992cea5ef12d44574f3380763ccc7215265896a242a909c027008e3f8619a877d0ddd1e9e96c84b50f4e241447d84ad10a223fa3d3c7a70bf64b646a384ad24263f8420f89189fc34b642458d47083e3f82909cd47070e4bda804c62324c93f864958951086e40247f0844a8f4f00646a392d9096a0d042eb848b006e4be44828919129a12b4197861f125610dc22587a70f421f2c3d6858124260dec64852f9896a107c47d8907095a19d4271861f11fe28643d289370ff14bde6a3803d006e0dbc64952dd86f60e1c76352b7a56e4bcc43d525b8c3e496a799c59f1de50a76348829d24e1332601e803719923ccc1c98cb499930dec1bc8cc8a5b34b6496e52f38c02107c43752e3a08a1bb40ca8702a5c310dc22352dda5ba0a9477652dd807a00e496e887b25b2121c43b848d10e54b7697b82a30da61ad4346922325ea4bcc96e92e1091a4b8a97bc039006e0a947ce80f6a5eb1a4414c92b2a5e700ec96c8e42a5e308fc17952b78bf64adc20f92e09a33116c68c5157861a455a977c23f11c1380670081b91c554bb601e803b006e0ddc1c88c76a5d74bac246849911fd4bae482848f12554ade2fd8601256d4ba60d681af19114b9e435808b007a445c41c81491bd54b96045803d1e4e16847818fbb1e8d4b5e047808b007a00e428e92d70a354b6e047807d25b54b8e48f819311614b8645a819312a14b7e047808b0d1e147296dc60108653ab68948eac98af00f401c80371986315c22d8cb4a59b15cc2e84d47854a4b3496c8039007a121c01d8eed1dce3b646a38e4308b64b6c346869125bb24d4459819310ed4b6e776803d1db200e46a3845b090e023435a86d311c244a443b823f1d154b66047808b007a00e428e851b0d1e4b5e21e8484a5ab00dc64b52d3806e326a968ced90b423bd2966d2cd0d5e023c04584b5095a1474047807d08663b9a966c2a52596022c04784ad0a3a023496682e51d814b36045808f095a147496784b5091649c434692d125a60d1c966892aa5a74b344a852d1a59a2412967c03d1db14b3633b86cd10521f4429884e309ca2132965c08d011600ec01c828b0d220a44938825f05c54b267fa92c785d64b163bb882aa58706b464652c187c21b1a95fc08d00fa094295ec1fb04954aee63381ad18fd4ae60d981af1c0d4ade457819312154ad60c491d3a3a609b2959c03b0072096414852b18ad61742957c03d006e324c0d78e12a50b00f401b8c9303663a128d3d285234d4ab6047807d086542a6379878906f642a2309c6110c26172a7a8c20f1ea11b6e36d8198a55719a43368178a5530c341b88348a1bf108c86f879aa54f104c1b252a58ae61872951c62d0ae6172a853c227214d4a86108809f0e0d4a7e265810aa53b404c0d2470b806204b4385529b887e4a66194866ea52f01f403d929586360082949c2130339453e27583c9229d4a460578050a51f45fc351528d8f4a1dc2945c8010fae1602944c67b0d394a1e34b866ea50b187c27184990bd60cbc8e3485189c62142941c3d107d549a62b59268a503137427984bca4ff0cec010527d8c460b2c0be823903f1442e0318061221549ee1168648a4f331d471c83751c7549de25a8606a4eb1f4c3f552738d1a49c636986b2a4df018c030861aa4db19c424f84e519c549ae7388cf303ca3a32923c4ed248d49a62fe858ca4cf163c335826ca4cb05f42c252638952488a915c08900f6018c02e922aa4c319d440b925f8f52286292ec4370891496e8ed8532a4b31294911525782b20c2292ac1590609494e7b186caa48f018c03090fb00ba007492352518cb61132927c7f30f52111a926c6310c39492e031806121f549263c788010d45491e1f583e908560d02919d2330d8549163e78532a46f0174030923699c745b43fc41e383ce078c671524381120214031805f244e147426a4cdb99b6079470450718ce241c4920c5f50d3d46262719188a47f175c2c751898ce2126c40b87f90f52462291ec439089116ae2d5866e9bc305246f0523b8ff61b9432347ed8fda1fea91cc7fb0f96160291bc189040d48d640f86caa43348646cc52318cfe48c27f1cfe3104948ce3b4905ea46309dc35086e98dd2202a917cf93061148b63d488091eb543ae07f90eb055948ae21983e8a45313cc25f522780c6017c86852258046011c84687ee8dcf1b9c22452238d1e1ad2910c089010e018c030921fa21a186290ec08700f6093a90dc6e50ff546768ce87f8a3a3474422351798ce245e290ccce7021a) (ReplayFast.packedGroup 6 0x225620c826b07c6082444a86c70bae1ab436a893b11c23d648f3906c98bf4bbc43b4c5d8a52317a17dc36d011e01f401c803705f6215c2198c2d8a9a03da42bc03d197a215c1bf837b1dc9215e76b83911da90bee36382fb257d20de2f9893a900b201478783951e2120161c5838d1e5d15161ba838106fe3c7a170c37f05c114ee27791e1007200dc6308cbb18aa14ac29bc45f1255106e27791e1007a00e401b8c5d1966480c629845712550b861bd83811e8909c613884ed05c209c429b86c7011a00f436a841b0a7620142a291291d45201601e92bf1d3e0e44750453b8daa02341bd837f0a76151495f8ea88a773ab47a1441b807600e401680a508360dec1ba837f0a7606cc4028eed1e3a3d0c6b9826b0aa6388c6fb83e3004a04941a28cfc900b1b54046808b007215242a28df11ada201413782e51e0514ee72f85451cb5106e01e803b0a76106c72b854525d914ee76b8ed90722151476a441b883606cc01e853b04d6387a29dc3950da24b2a20dc20f0366215c05286d10daa0234045803d083620dc61683910a7520de10781b3100a207441b85f320da3d947fa4857807a00e46b28d67072215146b1441b841e06cc052841b10ad30b679685491bd5215e36a808d011600f429dc53b05ca09bc814453b9df2151477e42e18a6e09c401e803710ae204c65e853b25da32c41358c6b1ea21b5436892bf190a06b401b803d257e321461688870c7a0b8229dccbd007a00dc409853b25ca32ec1f884ed04d631bc661803b006e31ec0b0803918aa0234045802d0daa1b442a492bf18c2322409280ab041e06b465182e504de065c39f8707106e18f47b452e5997a00f401b881300760ddc63c826b18da3d4436a86d1257e321c0d692cb910e4abe8ca906c9ea313b4661c0e90abd32f601e8037192632641bb8c96996b32dc1b88cac868b083c0b081eb0dc201ac1a286fd0e7e0662655c1ad1ea1322e01e8037191a32141be8c8898af04940a7485784e214dc29e853b811a00f401b8cc3193632d48f08c5706ee0dc465e8cab04d60f8436386d52252238464583e3047a082444a45378a6e00dc29d80f1193514ee29d82708fab137c91e453784e214dc29dc53b0a831504363418180320db41a0857d014600f401d837b07263b6c71d92fb030117966e8837b1b9914de01e853701e23b6229bc37b0a6e152e2a5854e8a6f03c477342718a6e1e9c4aa92af04e2122c3ea89510bca19ec34e88010f464b2c1ba848b1232113c2738856a59709c407885370f4e25543ea89510bca09c4245867b0d3a1ffc7b192af007600dc63a85a10d911f56138848b255e14dc3d3895506da00f401d80192596175c3ea84b706821a4c2c385d50c4a3da23eac537255e09c43ea836d011e01f401b92f719220dbc97252f781e209c2965c7d50f4e255401b80f10be632723eac36d011e01f41bd83810faa03c42198ee88fab0dec1b6808f00fa00ec3ea80f125f610cc43d8e3f035e38523eac37b06da023c03e803d086603c498145d38d3a1f543ff4271a55e14dc3d3895506da023c03e80371232127413885d319520dbc2198cba8ba714dc3d389551232127401b827106da00f419692ad10261a8c40087ff0f463d8c965844a84e314dc3d3895512321274957836d011e01f41bd838125ee174c047807d00764bec2198e5b04e2388297bc37506f60db4047807d08663c5a957c5370f4e25541b6808f00fa00f401b92af1232127497b8cb31e1e0e1c98252f786da00f401b80f119264b7497b52af8a6e4c3c20c87a712aa00f401b8919093a4abc98692eca55f0db401e803b006e03c46498e3b07263b6c97d92af10f54c3e29b808f00fa0db4219803d007600dc76a8e53196203c4985530d99663b5c985c26b04e20c52976c03d007639549768e52862b387c1c88e1c84e709cc1c883931e5d09ce79383951e5109c60d7887a81a3168410b87070f0e0d440098317062a034413982710d3a1b743ff53098f121e1c7df8707001a033229bc5210a6d4c1e1b98ca6a5cb10cc64b45378a6e0db4047807d08664b92979c56b0b1d4b0e3348663090931f69618c7ca5cf218c0a488f6a5cb107c3d3803725ca4c1c65d52e5806e107c0788c96a11f183430590378ad6164a29bd2f301e24b9c2eb92f3083e0db4984837f26161a8c40487d10a6e14c4272826b0146023c046807d007600e42198d6d1cb638840928025035e0584022908f0dda0ba481b92e504a23aa2972c03b1cb600e46b6820f100a066413792e4a6174c241bf92f3083e0db43d3808f00fa00ec2198e5b04d638840d78886a6131e9c983841f06da023c03e803d26094c1e24f849912454c162198f26a5cf4bcc20f9305260e03c41ca803d00763cb472a8f27036e0a84973530786da023c03e803d08663ca2982c37f06da4bcc0788381011e01f420f85d388663d122e7c5d30cc6173a979d2f301d6107c1b6808f00fa4c142198ee4a60b00f420f836d011e01f41bf84331da94c0e76a930186ea3b2a979c41f06da00ec00c92f706ea0e0497f8e3f1ba23b2c77480a306824bec2be8e15004a4bca97fc36d25594bf60d98e82a5f7006481d52f9801e0d4297bc03d255a3b520c0d2af1c260094822816103014bce0b081af208a0606377873703014b7e33c86c8a5b30f4430a52cf899a146a965c6570d99)))) (q (q (ReplayFast.packedGroup 6 0x1b6e12d82be869b0c341a64015802a1b6a7a8c4150282146a78ec163252523ce47982c5059226f276fc2c5059226fa756c0c1017a1572711c5eb1c45397e34b869506cd39662f585e10be6309a72bc37b0b45204e4098e518bbe17d452a481394ae178c5f2427384e6204a3f1c0b904a10b861398cbf0fc63312139c2e104e5393e7118be30bea294a711c5f70be629fa700c5d90bd617a45f24df797c6177c5f04deba4ea19226e8c037015e3eaa6b9c13b02093566270900c9a8f15dc01045d38cf2174a6a2c31921e134ce18783c69a4f16cc9534d258b16183435592c0832f38040d981969a3f15fc19a4d1d881a4b3a667c579079e1852661c13d05c932ae0eb82029917189c36588250eba1f6462ec2750cba16923dbc5630f6e47c262ac21b034d314e33d856325161a7a48ccc531232125448a4c5389361244495444789be10e42234c458f461f3429c4c2f8c3e191a616c6c91eca1a82615c161195524fe37186a2912b476c29c4857899a041a41bc54b08651d3629f851c839307243a6920e80cf0274033483189720f1a40ed1e112551fce17687710eeb200c8364717811a022c172470b85e614e43e887748d5b04b422f80cc8b47168c1c3838d1e51168e78683931e21106e27583e8832f06bc70540d183fe40f2006c08f032e01f41b6843301a2003401e80370836324c648836f192d065e068800d032e00f401b841b192632441b7854b192d156e01e803b0d2617422a7c379260d03460cb80d10a96023c068807d06da10ca068c54f070e03440cb803d01e23b522abc1eb00d5153e068800d032e00f40788ec684e315ac2c640d187020dec1ba8271001a065c1b6808f00fa00f42a7841b260610cc01d8e39188a117c09683fd091600b42a88dcb094e12cc051883118c224ec06886a323ce19322a7c03901e234f2006c41b001914ee37287770c921afc175441b81e2065a1eec6270b45060631391fc801b00341b683dd032e153c956400d806e065c138836d007600e4016818107fa106c64b8d431c7e0e04096845f1dd24bec0758e151ba200940d780a3008a1bb43c1870f019e2034006801325c60d4220dc27103020ff41ee8037032e13bc01d803906f60de492f8c75185631443f980eb025a117c62d80ab0a56106c2ad86ab091600b42538c8b1275106e01b803918a2117c09687f307fa1b1c01b803918a230ac01d8c75091600b43558c8b12a906060cb803d1daa03ac01b803d192606046e643dd832e09c401e84ed07c213ac1ee8d470a76106c76a8ed31b3a12ec075893f0a56373229dc03709d6351c1ee83e109da325c64a8c59097603ac49f852b18b5106e1b684eb1a8e0f741f0827109de00f401c837b0702350c76f8da11dd2117c25d92fb04da24a41a2c66d0cce122217dc2fb19260e2c76342fb86fe0dc46484197832e13b417d43158cfa1a8217dc36d255a09c427791e1007a215c17d80e9062a106c97683451e4e37ac295930a868b0db401e803925d60e446b1845712290c5627782fb01d247841b6831525d6115448a431589de478401d80390a760dec72d8d6d04d6117c71081af10ed0bee074855c832f09c427791e1007600e401b82fb068a215c18a86ad07fa155c6448cbb18aa31ec056820f08be20c4135870b18de40940b081ad032e09bc65187171a8a155238bc0e90a75155e35684ef23c200dc1bb84550aae24ac0748c5c8d5b00f401b84ef23c200e46588cb318a6149c22b855712550c5642b84ef23c200f401c86ad25da0c541c88d631d3e115c6174315807a4bb427780391e4e3a846b283f30366083c13583150aae03a46f5852b106620722abc0e90aad1ab627791e1007600e41bf837b1cb635b46308ea8868b0bec1388039005a1ab461692ff0e2e0dd41c0837f106e22546998d5d014a06cc135854d1a3e344c01283e3024e0d14667489584e20bec3568c2d25fe1c5c1ba838106fe20dc27791e1112a3184757489584e21c5c17d86ad185a4bfc1ba838106fe20dc22f84ef23c222546179150906f13bc8f0803b0072349c7288e6108be225238bc27105f61ab461692ff09de478401e803b00721c5c72a8d2507160e5422b8e4f112a396238bc27105f61ab461692ff007a00e401687171aca34bc1c580a50366083c6ac826b0a9a347468783d7004a049c6b08045240e1bb238bc27105f61ab461692ff09de478401e871722a63a841ca8457112a3a9238bc20f0d5a06cc0528271025a30b497f84ef23c21c5c1378837007a3bec6618d45811a022c36a82e4997b02940d9820f0e0641043768005008930b6356803d05f609c427791e1007600e46168ed71a8a39047448c6188be30be0d98876985b00f413884ef23c200ec01c837f1a7e38ec942883788ae21da356c039006e1ab461692fe8d5b4bfc17d827109de00f401c8037106e32246598c5507fa04b422f8c6123c200dc2eb8831185e00ec63d803918aa00f4659802d0d8e45ac35688e11276090c645c0d11ed13186138803d006e20dc659803918aa117c01d8c7b05f6322427791e1198a06d443b483784e213bc17d91e1197a322c41b845518c120de01e8039006e314c65b86c708ae1b4441b4cfd86fa0e246524cc381d2156265ec4ef23c200f401c8037197a3214629845718c132f627791e1006e11541b888951906318636386d518bd) (ReplayFast.packedGroup 6 0x1dbaa1bc43f0aea4e62a1ac43f23594f6e3dc93daa8671b9c35141c9841a0722a18c7a30891494e92987e6a85f05f468d542d80f21f24283542b853217fc7d254298d0610ec27e9427a3ca1b32a12c7d323e1469e24c91a6a1b317fc86c54239046419aa10c17b04d9507e25486b6a83b424c3c88d32a19b13cc8664b9f89e62e7aa0dc23d1eb25066a0582eaa34f107c8d3541783261692a0ac40d0a2d10b6212842ca827007c2215411a2620daaa07c22925395036041851c9ecf3d9c350540b8dca1dca8b7c67d22dd4cbe26f8439265e164aa04c43f1efd501e30090d88f7f1b943df5405847a08ec51e5403847e2a9a9ecc6210bbe189c9ec5401887e0d5419553ff9ec6470a9fec23d047629029fdc23b0c914fe621f866ea05317d411d9028a7ef465435146cf8d9e1922375c6eb0f41466627991988fdb08f43f653f58f7212fa8d4c49923523f4a9f9c4f526554fc611f8a0ea7df08fc50a53ed865a111a9f5c29f0d6d3e861618fa1057d4fa611e8648a7cb08f49f253e782ce17429f2c23b14851b3e3f38f630d9d42863c790a0a7c710f49d953e1883213bc29853df845206922c8c56b0b214f7627792de9faf3f5c35053db88723db28cfc56b233d48a621c9228a7b308ec9db53d7847607c2645c68519154f5659b849916314f369e68b96a7a708e417553cd893e2e12950cb1d093a2c4a1e4c40707920f925f3c5151dd92ef65f392a1177a4f3298ec4e326394f467a28df90a563d32606d3c505792f9e5f393d118192f9e5f38bfb092e2f029e8c491093a2f2a9e7c3630b9d30365ef848f18194f365f68493178d338e3388ce2a79708649e4c0b3049d4f1e02f806105813c1604185169bbf4f1c782852f1bbd4f1e29485271bb537766ee8f030a563c1a9e2c26300414f0e04a8083049d4f061f580b508654efe15e860f0cdd4ef613185710cdd411e0189046a77717ec35b535589ea12549aa92de973f13d45cf52c7a58e1b2a9dcc4fd25bd4ede8f4906ca76b189c2ef8646a76717442e693b188260d8a2e9c4f5092a174a9abc43b26ad4ebe3a8877305d54eb625a8fa4a7571dbc17953a98c4a19228afc48d22bd4c6698c869e8233139408c535189e64d429d3c4f31fe915de34a85770cdd4e9627e84f318194e8e9d18c1909c227ea9d1c4dd09ca27d29cfc6690cca4e7a9d0c9c109ba270a9cfc1a10ba90df61c7838906fa3c329cec4fd18114e6e33582bca0df41bc35053998d2619ba800c729200114b612f82db0579148e2968523272f0bb49628ff4a72b13cc412900aa72708e47c04bef97de137427089dc97df2fbc27289daa7233f5c3515349a69211fa9c7c6230f1d4e3627384df09c627ba9c5c43923a14d9e12f82c326ce041a9c4c68f0cdd4456083911505814e1e27a86c8a70b138c4d150638ac619ec83151a3a346163a9c1d2c726854e0627a904ea6ff1a5414851d18cea47429bec69306b611fa9bdc43d08fd4de63129342a6ef05642ac5299864e4a629bac491093630229b9c25f05a20afa9b8c00d115d4dbe0a49022988b3114227515f89ea457a9b6cc23091a30429b5cfcd105544560839114a6d312444f3536784be0b7415e53658cf21a046135363857a04e40835361801a24127d8cfb10b054d7e2018432a6bb1a342ea535b8d2617529acc0ff13a54d5e27e84bca6ab2184298535381260b927eac5331faa1a729a8c4f518054d3e33c916ca69b003448848d5801a23529a5c0bb00a110b62168096a69319a42e55347887e0082848d0910d414d1606b9284a6871a1436553419efa45a299fc5df26561dd63ba8824a513177c944533d8cd2198c23f533b867e49a299cc6270bbe3da299bc28f266b04dc0835333817e10ca998c5e90c914cbe196844ca64717ec2b5932284e317ec138532d89e60b84834932b8d02189c3645329a3e219240d685a4a64f1a3c254847ea64b0b7414753238d1a172a990ce871b7e14ac7454bbd892a127c5de42e188724a02139c27305c14c7e27e8c0aa63b126c227531b81b203da84dd1f116f90bbe84d82eea6333f5429c515fa0ce21848af531788320fb298ac5d50b9a17fc1b15313811a0082988c42b095e1552987c33f0b254a369468a18a61b45fc7ad530b825e025a983c78f260b200483642538062094a44ac14911294c0e30f86c2a5ff126424d89d6a5f7126424d8be2a5ef08fc79c52ef8bce4aba425c00d10954bb600688fa8233052408c52a18932126c2468bd0a28f04bc0ae50df8cf2338a854c0a721bd2d8e3428b6298a702748a347b78bb21eda2edc5db18a50f7634083dc99b7029c85441e383c6336a72bc05525412436341890c9ba3106472b4d5980ba3742402c2c91ab1155e01485568a9f0e042a745458a8a2012941c4eb2505379e0128de6a5d70284034520b826a482a972c0c1049d131621d84c4a33713748cd4815842a2052699c3ef1a65347609d8d1ca5c704ec42b50a7827a429a8f8c5d923e13eee0a08fba9433138c50c5117826a445a3f7c09b0fdd4a7e09d929ea4b31b4492c514b8276452a7bcc2211ef100562d08014a59f1054965c225012d4ab6208846b22054a4e0b381a4a5171d3c0fa52858956121a92fc5dd02fa188c5a5520f843606aa901c1670351476e33585d0a2a315b42c750298c9e479c351500d8cda0a427d5c6ed008d)) (q (ReplayFast.packedGroup 6 0x4e6e1ba8f18925300b427a84f312514d8600692cd89ea23fa8f3c763055541be271849b20dd473e8f3869ea38300f401d8e3b08be390a4aac03b007219ac331829092a3189c6b4487ba39e0122016c02d10f51b9e373869c929b117c8aa490584aa09d2474c80111971e8c97048b58c4a42ba29bc695256500b64828537007a00ec016895511371a34966402d805a232c45a402d920a226c4a68537005a189401e803b00724bd412c869527aa2554148829511d2540ca7a49058a6e00b42d88905116a0a5c95949058a6e003448285ff12aa232e44d894d0bda187c01686250cfe490440386e50c9208fc47482a1005a189430f85ed2482201c372864708321924116800d120a00f401d8037257205ec7ba832d0776122c7b3489b8a6e226c2fe9360913714dc40e89550ad600b431280c92382226a40ec56b007a00eca384537805a023c0468630805b20740068905005a255446589510bc61e9c00689051196254431386d3007a00e49cd894d0c02501c6bd85371e6d4e6e006890511962544994c6810c4e0604495c5630c3e208c41288270fae1f643729328919700f401d85ff0b9d00b6016950112a120ce8bd81d7273503262fa823b0c424eda016c00d120a00ec01e85cf0bfa253430f85f50cf241b43ff8f630eb215cc9ad892b0baa1a5401688b529fa4edc314862b100e1b94327881d1066023403e8039006e1b342829505119645ec12794872912063c30f85f5035e029c7bb8f75212619742b2802704ee032400b5505916a0234045803d05520954173827708be0a8475c54fd916a0234045803d006e08ec44d861703ae0b9c465825504ea1b3413b81b308be327a40ec08d00fa23a4128823f103a00ec01e85cf001a24142ff89550bae41b43ff8f6329fa15cc45a86950ba9540e01e803909164b0c48c481d91d201f4046825112a220744aa95018cf64904a7fc7ff1d6b3d8c0c0481d847e178c75a803d00721e9c27786271d4e3a3c69c845f0d5e207275ac03d00763ad475285a11c6553f6137808d011600f401d80390ae64d6c49582e51d233fd4748845f1a5553d630f85f529ea08fc8f4538d88a22464491848d12a904661668118a62313b498847b78d021eda66dc3f119b5129634784a497df4e345f74d59828235622abc09f0aad532e27494ca9ec31a447b04d2587563492851c0b52145496e339925a8dbf00c436f530980624c22a7dc387004e011a8aaccdb06f63efc4068013000a4552799c0571e654e3e339938ea9f314c443086cca9ef0d6c25583c0a9eb17bc35154f38ce61e3aa78c57506c5129625286b0a9df08fc7c0517fa2fe1a7aa76c21f23f153ae0a484e50a6553a630b8f790ba9539ea5f824ea9cb017403183eaa943151465494a1198946a627191a8a9c70fe425d9208a717137c9c55313810e4c4aa70c6970909537e3358663051d516e33c945aa9bb171433754db88721132a6cc14105c54f5634a85d096272c4c9ea547f8ae206142c753a5a74a51fc60c54d79c6e06bc64754d584be403a9fcc69727f1534e36d81331f4153460b3900ea99f09648d654cda5da003424d8904a8c35184248849d170d532e284885ea993196436654b5838e52d2a63c05f00c20b0a94ac06325290afe0a082bea98b071c67c54c3880e1472125c07b010e092a9f1c66527c553062e7945f1f594a1e21e9286a79f517c9e754bf8432087c30b54bd9d02339c0f58e10a9770b2c96352eb80564baaa4bd49716aa12745b054978936525a950ca5d03262fe2589d2a1093e2c4aa04d409295152e616593d2a96f326474481b31c81513e03f944ea96b189430b545b8d06516aa59c0d7201e46f4a58c227034d49263389248a95f0b1417654ad870e0712a55c2c520bd52a612c9286a94f0b1c82f54a5879a0f92a51cc871d2e0dd474f45e58bca316aa50c3731965527e00692b910dd5276525885114a12c4e5868b1309362c62a4dc695291e19baa4ccb7f09ea2dc2a3ac31929214ae6a3a8c67257237faa4bc49f169d52561bc83931925524e55e849b156d524612e8020a1bf19c486f548f84c20082a34c03b011a51a2a46cac315ce1264567548b827e03daa3ecae709e62b82a3ad47d28e95226715845f1a41521e642845f189d5216006886ea90708a40d34f678cf23d9a616c679185932f60198cbca9033af42978dc8a8ff13d4603547d837206b463a547b993a3a340d98e44a8f313bc3ba500f8d2e403aa3bc66d05194f569ea8b22a79b4f345c88b9d09322ed29e6d3cd093a126c5c554759c4e4ae463f5473968a13f45a154538cf2514aa38c5fb0d1a1742a37c1350a3951b609982e2a8cb519471381b718fd51ae11f92c8a8d300e404582e30515519e11f886ea8cb06d40df8c748eeb1dd496f511185a64442a31c42b229151865c284971725517e34985cca8bb0034447545b8d02304aa2cc08100fe0b92a2bc31906cd515621583baa7eb4fd440854538d061a1459554518f221e62808c68d0da212bc80851e58d0613f421d91e50d91513e041851e903f207c0c0544d865e17c480450bd885642f2a25c42f084e025aa24c2cb2725511e24a8be8a88b1a4c3378d478aea351aa21c5770041510627e91948f63007c0c544658f621192a1fc65f097d4d3e833934f104950f624a849b158945be24a916ea87717b453a54398e9e) (q (ReplayFast.packedGroup 6 0x116cb25800f2bf1592e1bb964aac9b103c10f9612ac97049422d9630a1770fc41b790baac9315b42c956078632581ab23c4ed086559160939206ac8702f4128564185d23eeab1fc4eb09a517262e085c90cdd53762df94dcac7b1bdc3cf8818ac770e84878539f84c24e7c2bb563987fe16841a5563787de108ab1ac0a3008d58ce94f8e1cac634c241a4562f808e00241a5562d86de4422b15c7190f3e108ab14d0d7086540ae815804c8ec30b143b0555b814a556ab13c7190f1a0d3ab12cfc1019d588e22f834eac4307ec127561f88260daab0ec13d01b1586e05e8130ac330fbcb0bc30f078958561749458aba3050430895d10a3d45d61d385bb22ea0d92b09c0370172025a3a6c4090e9958467e38020ac1f020404186308093029c024560d873a0142b05c451019916ae2d885aaac1317f484756078736349ab02d60519520dec78b560586de0dd465d560388de11a43374d159a22149c68a560195522abc24d8ab4abff049422d80ceabfb1e441e2470b859a139438555fb82061b6a44ac2cd112957e6820930918cf004c1a441b18362386472281af193906c6afc81b70362319aafccdff037a31d2afbce3f1b6e390c6918e3b18ea0fcc4a655f5858604e415e55f382a61572a3dd46528f5575e0bd8caa98e315cc9ae4c6589c613944b94c638a36490c04b41b598e2318caeb81b518e2318caeb8c6498c731c40dd81bd036231ca0dac1b518c557c616682c5135557be55b84e7130d405e3489016abdb0b2c1668986abd70dec1b78cacabd30e1479355e7896612b428a55e5803e0d02497c4ed2399245e48b8491093624ba48bc917092a246aaf1c43709221122af0c05d00c20812aefc2a5283d4a96031806125495776333866b0b95576e30f924b12c147ae31091ea8b47175c1c085a2abb3021c03d805d00c2094410255d7836e06fc0de8dfcabab021cae6c0852b99489621d84be85df1394164814905dd1ff604d922481f703ec07e87fcaba748ac19f94e4a227018402f9112912b139444a51db8cce476aae8c51d2b9f13a426b55cda1c60b8aae5c06300c21862926c089010e018c030924ca56f0c4c1fb8373256e0d2aae4c10d0299571e21583c0a1c7018402f90e2ab8b13ac28d55c38cce09b2ae0d5c11366138c4d655c189ca139c5b055bf8882458aadecb9709ca26f2addc1fd043a0b0c09c8096ab73278c27189faab6f139427189deab6b56d427084df135956d64d884e716bd4e869d084e509c22ea2ad9c02103a63032ad8c52905e156beac68fb6ab5b0b3c272878ea663187c99855ab881e439aad4d08d0fdd569e30f9178ab4b029c8ab55a3aa8e517a7bac61f1ee942ce8599510ab430d0c23f4199841e0662acfd0b3009556763c1877aab370efc1f183c0a9f7029ca7d517f8cfe45faaccc9191275565e5ff92fb1845564e24e9592ab2b2f6c97d8bc2ab27127c5fb545fa8be4d6c1ad860cab231a141649234ab1f15cc30b558d83ae07740c554178d12505aac5c2bb22964efaac4c2c51f0105c60d2817104d9561e113929ca2c7458cac2cd7309a1404e01f81c49c3b19bc2ea90132b0931b6636837f1c39561611382810349560e16582eaa9db09741364e99849a383e0c492f29c0b0e1c74c4c7d882a53b2374c67f0bce31f4374906c857f04ec15f4c7d83262412638ce0518fa31c2702ce05036606bc7074e059c0a06e47195581847e282aabfc181156501e601780a5041a01e2abec4f325bd119634184650d9955ee12a82aaaaf319fc92042c183ae0b0415e866b25c6186a0bfc73d0e6e05faabbc5d90c4e1a047ee55759d72167c71b54778cca51daab9c167050a475a00ac3ff00293f86013830f1fc255c604d8048aadf10141b447618ec23d5aab6d343258a47baab5c67509ce1e3aab3d5692ace29fc2ec8a80a39f473c32755698bea17a42ef8a7caacf17b42f18c26aab70094aad5565837e0132ab1c025008d09fe0d581a704fe404aab0c2a101ed557e06180cca42348440ef555d8972041aaadc1b9008955661cb8d44aaaf0c4c1fb834aaaab008c02355538c42187c55f55518cfe19f4587554f821a00a403447818f021c02aa6c9d109e6273a877c6d10abd377e05590ee9bbb377c6ee554b934625e40c989f8aa9315ac2fd858eaa8f05bc11081a4aa8b02e4aa1c21b04a155066108bfd0936309aa9fc40b06420daaa9ec3a300a114ee31381810bc608fc413853b105554ee10f909f1f15431e1bb90c6aa730f448b155378c5213e43645535845206aaa99d11122e242ac18155318ffe0c52252c6d10949507e347941ea69f12549a75433886e1244a1954d1852e0964a6894b2aa5f0b34176552d8cda199c241552b8c4e177c85755298fb6209aa93c43d237554961ea84d0aa47088c1735521830241348f84933831224caa8fc4e12a3b0b243c7551b852a44aaa59c297296554663e688230a6218e43644fe59fca12fa474c49111d24632a8bc5a10b3a3b6a7f1c6851fc63fd2a8ac3fd2551544e1f8845b255142de05d8037028242daa88c3f706260d22a87c397227554361c5911882ef077c0bb8614aa1715b430b55098ae645ea812d0250339541e96294aeaa0b00b447b87a70d1e13d44705503807a00e44599285115d53f676285a11d7153d61e18614a913003447f547181fe422aa03c43708c5) (ReplayFast.packedGroup 6 0x2a4c2228aed09f2189c50b86050326542caa38e350432093c0aa80c11b7a14bc72e44f98a425234567848d15b20c5c222827915da2a4c50b9535032613e43188083082a10241278e310a4e38b227cc22b043e38a2222c4450c5e1484567948d091a2b6418b869306b615cc27c44458a4209e456784e3291a123456c83170d260d6c2fe8aeb0c3e0a8433a85d709f605ec222857325261752222c61f0c4a19243f487e70fae3d8c2c18655088a1b2227dcfb704da2a94336866b132a547494e85d50fd24ea218bd6832a3659ec16b90c50bfa483213cc64d0a42267c24d848d0f6e22944548ad92d62580413c8a932d06546cb3d825905ae48340b39435004109e6326899f0f6e1484b5896010542267c24d864d0f6e285c13785212d6258042468ad9291a138c116848b0bae1a1418b861f0c8618dc575833f0bfa15b42c98aed2406064c222932b104a20a43ae87d90fa216a4a0b8535068619740a1830104f2031407b92851f3643fc72e444589de5604a3e431789c6126c3db848d15b2285c11a82410916148418b8aed0d260d6c22284ef26f651f2222c49b091a2b6450b8aed0ae60d6c349826f088a189427cc5d52a8e185a222c49b15da17f45758685046a090424686750916175c7ee86c9083210742978823104a1f5c3dd875d09f2160c2c0817b088a3edc3fa8aa489f32bb42fe8aeb0ae62b641ad8693114622a445388a50bae196c2b284f9031a06b42ea85850c5e18b41968fdf07762b840279281012e0f14090870489f32bb42fe8aeb0aca19743428ad91152229427184f906a213ec57092291e6609e227dc57306b61a4c21e92d909d6453c1e890c1236216d431783e9027e45946dc44f98d261a143c28791078a0b8413c8ae1018a10f486043178d0a285c45188a70bae165c0c986270c0a13e49958fdd1046209420c841d0f761f6419f85a9282e3f7c18b865b15c20d2425e95fd0f0913e631381930d0a13ec27c85270e1a191c3c687eb0fb216a4a0b831706911fd612a87f4ad63267c24d864d0f6e08fc50b47b789161edc34685ff1fd22a9c11f8a088f6f123424596b115722b5c3008ad5141a08fc55590031fd22a2433381930f6e5ad60bd906aad633facb5893ef15655ac6a10823f2aff175c504860114260a94abf5581887a46c2abfc61f09c619d4313957f140656043f488230c8e149c99555818fae47c40bd912aaaff189c30f934310461e3c1668968a8433fac2eb8aa70c022ac450386810c4e24acabf499f845a193424585d7156e282cac08aa9133e18042ff8acb159a400c54386891fd62b149f986271255267e2eb9421133d56c65668c5d8c4e42ba4cfcacf159a19ec34f87ff0eb2201c3ed943d1416561c5438193133e189462e5587a9a2546a4cfcacd141609bc0c9899f240606a412e906a933f0a844cf54218c9a2adc567943d1416175c2fe8acb0c3e561c150967b150e19fcabc8801100e1ffc3eb86e51ec656c4a2f85610cd650842c155b18c4a191c29386c8ab0f193455b85fd159e50f4349835b09164314150906b2a3619b4ac3848501b60c02326c52106da126424f8493291a2b147f58aa92b021264290849f06da52342498ac51fd62aa420f85d7054a193456685fb1596282c126861f0c9e1fac3f387f10e8a3d8c3bb95b12d622a1ab59d0c522555ac62eb9081153253540c685bb03860dfc74255b1ab623fd2326c6810c4e494c326478180560ccc3c08068a387158432a91c30c2d5abeb2f86692a715ab686f918d232e202c2928777295d5aae2569222a24b44942e656a9892a0c528aac3f122a95a9e092814cacbb15b4b2f9649250607fcb2e49218da62482b52c5b52a6950fe19f8594930b402c41187630f7650fc1564983ad4a26141628982ad4b0b2c16389a8ad470b3c1668aaead430b3c1648aa4a8eb00f4a3a561787f6585ab4fd13106c55a7600f91a3068156161fe845f06a1477e1fc91dea8870964a679442a1a35614868569ba30e06242c95699825e041ab4bd13106cd5a562208f7ea18312ac8604e598c360f7c1034df79cb237dab49c01f03be089466756918bd242bab47cc7f1d0e0e1c7414deb8bda18843138deb24bd5a361648ce2ad17075c10350858bea490411f9084ad1312d434886b6a64b034c12f9324ad0f1804ae186b6ad0b1b141f6568384b20a5c8d7568181ae129cb3d81a1004210fc1af8484acff0a5c895567d8aea0d7c2e5567b84b20a5c807567986b64ac2b3bd51b1f6e43b2a0cd4190c91055e0ab9148aceb0b3416289b0ab0708f4ac149cf89ce273ab39c42b1f3d59c660284f5182d505609d9414acdf097c085566d8cca19b4147566ba906185a659d605070e32ca93ac61f0bb2158c32392750b01594e01d9652acd303047cc56678c4a542ab32c60d298109de13b84571fe949eeac782030c4a49eab31c2cb271d59860eb861aacbf0f4430d565da07a02d47ef55b9ab72139c2728bfaacb71b141f2964f87d647ee05a903ca24b19ac331828c8f2b08ac8fd471f8152593a38ac3f3014212ec080871f0e2a1e5437f83c7001201a2700c0ab224937de7008df6acb318c4207861a929b028c4a656578796456ab2ac0810349594e0b39610aca30c641b144c7898e041ab10c2192c414af610c92bc80930dec02447398e721bd2b27c2110e0d592e1f8812506ee))))) (q (q (q (ReplayFast.packedGroup 6 0x545c72247dd81221f72b69c1050212022c275955529215b467e08194ab3f0dd4acf56cf84b24402b66c16700760184aa382592c215b2e02c820d0e0d5b260608432ab3f4424013959ea15b3c9c8569510a6d74dac0c04d4d88aa115c6a656c7a07a0fa2b62c1d502f15b0e1e8915aad835a7c2ea56bfa2a20cfc30556bd89e61b32b5dc6730c3e54727b6c7630f760ab432f8f6ca99353244004805a0022012b5cc0b700a15ade33d85e70d3d5ac62fe92f2ad1313cc8cb4895883e2252914c7c30f821da44149228acfb00349cb88aeac9b08fc4bf564b8bd2393ab16c61f1bd5588e317915a9fcb139c07f84391fc957aeaf587309fcb3f9482f5605807a0f0446a498581fe13844c25601acda089c8064db39b2e18f46d950498b164122afec05709760fe4a1655eb8e260652879c09b21e553263d187d4a6df13949b75229a99248a2ae4c09d00d556fe0a4952ea95f0524a5755bd80da3e62ad8cebd1d0218f4762485f887a217aad0d5bd09ce138c4e14db99b72463242fc85f09a13f8e27780c51fc55616277919690bf10f442f914d090155fe2f485f316ae0b244e94463887613f4231530982464c229f4c62127d1430634990c08e9b05043a6557787fa588aab8c0ab2c95559609280cea70f1a0c9c3555f86f257aaaaac3cd2b7d553e30f957680f3016403c53e3813a553a052c0a52ac9482633493e2a40b06cc9024f2787ee4822218c6d31e4d055e2188156aa6b0a7cb4453cb87e258b20fec1fd279554a6349967caa2b07fc7fb54f980c65932a52c09b2aa9521e0119570a9031154a8a53118da24c42a3ec1370215508601b8ffca49f19d4927541b8596506a98ac68d26294f8e22093e2a05318848145229858a0ab285ec4eb29492f4e27690bc879313ac1e4457789be48a2130c2610aed2f265e484f517a535167d68d4507d1505e2938ebca597185430d8413259550562669414a6130274ae441958252557a022c45f00660114ac28193032a4082022c78d26121bdc0c88044a79308049e453d789da0f92263c13b098d4036332900c959b2b34b02837f06ee0dc46534acd959a4f5c1c5838319614f5e786839119492b365668f0ea4cb499476a53ad89da10ac19f83e48e0b1b4c38253ab99323e6c7725143a2864c6a385c1490e154ea627a94f8a6f713d465953498cfa126c27186a1265320043d195e2a60f17fc93952c58c4a1dd2659c149196549d60d08178a34f138c8d3523d8d0247a6313892b2655467633a919ca35f1a0c84092c50d9946567b080d8a2cb138407f93f4a1d747a434f4749824e1d227ecc69306b64d22325c6cb1fb2192a858c62120ef19c49834fe78c6e0baa793c68d1fcd39762b194169c6b0b3c718c6210ff138a612a90ea9bd70b34a774dbd859a1fe26dcd077295d32ce7fa92c52a5d2b366598f26958b17fc9d64abb8c424f5a55bc09b00460114376870f0f060154017812d07fa1ab422f90210026033c0ca835082ff06b40b081eb005205fa4cfc23b1bd522a633986751785229630d861511470894318481fa4a6191a3f5c62724e91d2602c87488f9b520475f47b78ad64e623d5c627030254a42d24643aa8e06ac11382bc8a6707740bc411f823e1a3c7f582a5095a3edc92c86b7157a086489582df1d7d1116aa391710586089c09c82e484f30a64895411f84f22a9c55c8ab7088a0a944c395ef2bda047c4288abd0da23f3c35a868d1582207c30f8532823f2a9c55c8437088a2244447848b096603840778449233a2af43d587a32aa6052439587cd230e55242c9811f0a7253ac126833d0ffa190c1b3948684f31b4c13c86c68e0b0a8c326c26d0cce1ad22d4c23f1d1914ce3db8a08888b19d455b43178d561b1a13cc27909da2af213ccab704f2123418b868f157109e62758abb09b61b4c7f582a7157209e430f8abf088a1acc93986631582163419684470f423d8c9f9444589e21fac560932b10461e8c91e431789163fa213cc48d087613c450c87a10f461ee43e6908b0cea136c8ce8533021e261a10cc64d04f2086418b848d088a16a455c860115a916a638284451fd61edc2d447eb8bf617fc55f47b78f6e2afc2fd853b15811ede30085ff0a762ba2382c48d0e0a2832222c7b7088a1c163828feb140d111615287b70c3e138c33a848b0bae488c36985a90fd617fcaf684448feb44ac862967a8fd7187c27186752652111416689928fb3534489547b78c3e12342eb8ab9141a0a942ff8ad70ac6189c32487e90fd61f5c3ec91f1282e05ec8958a888e0b55fc50485ff142916a655385ff28422aca18bc21904f2193424585d7156e18042ff8acb14162b342b1861f0d02189c4958649270e4cac3f58ac509de13cc3ec868f158e0f7421e95a0843309e42eb821909360c5c50586792482201c37285a90c9d0c5e10c849b062e2aa433c864d156e09e42eb86bf0c3e2b2c2fe8acd1416189c9208775101614a485843178c9a086424d8ab70bae0c5c30f8acb0bfa56c22d4c527255d13ee2728988862f086424d8317150e09e427d852714164654abc43178c9a086424d8ab7062e50f229ac2d104be46ba27dc67f0bae473a10cc5210432580456784e30cea523413c84fb0bfa2bb429d8a1689f7175c575861f088a13e61668994888b3ce43c7852f27550866567848d15b21484a468279062e) (ReplayFast.packedGroup 6 0x37146b38dc099d333a40568d6a99d30fcc096870d19d236ba038ceeb1d0e3b54200812d08be003c067807101521c643898df10f1a345a007d5f9001e58c2684c1251bb5334605680ab1b7d245e8b881048e1b015c82346df80c619bc19396d68b8f16a48ba83b501da03bc07383b72dd6059c01b89171af21b7c2e3870d29063baa386c36d02ce16d47a38f2b1bea3aac78d95e108b60494054830d1e7a0fdcb1846df8b5203b41db80c502ce00dcb5281a52406021c04880950b7216bcb8482692e16147c77a45c7922e35e42d4917501da03bc07383b7018a5bac0b380370e1a485c0d394b12906021c04896010b8e3bc413780ed19a21b7c68484cd1bf655c479a4d09acde0af408546df815a03146828d090dbe0fc476e46df80621b7c38380c30e2636bcaff8d849a13016402b8d908e1b09bc062836d02ce165c2dc85af0b6a09a433795e11ada5be468485c7015a1c3479f8f252ae237ba2e3c5c71d611c3602d80310e1a1b7c3c680c32aae36ba6bcc5a9076a013cb758167006e485480c821b049e0804b884d6d80be3dbcb8581069ad702ac6e14ce98c7a33a248bc1670b52245c2d78625006e35acaa395e10c2935766ae8f0c9ad71894ac74d37ac4e033248bc167076e031490194b11a6e1a4448b4d378b52485cb3386049a2f00c41ff845b22121c7c6f14ce99b26345c6be4cd181da0314a6f803706560082604c52b2dbd16a607685a924060edc06281672dd652c4a6f8269296603bc60483b92a7e520c90b861c9813059c2d481a7010e00dcb75920301da0edc06294b129be0084b00921718aa0e8c195858d07b6081486245a982ce013c1db80c5006e302434a81a312b216a416c910b19a1019e6d38ed11bae33cc094806699a3008404b8357254516a61db80c502ce5bac604895903461a54137933b218a0784134859701da03bcb7a804f01ce0db401b95452b9a5c246a380212e160c2c1ab92a30772172caf08097216e18948869661024204e4a8a85a919e233a46e78dcd1b9635fc6688dd699d334dc81c810d0e3233a46778ceb1acf1e34a404d379b4636746cf95571f8257fa678cdd519e204346d245a98b523a2c6ea8cf11dda3b3c69b80a900561e0424d8c528b5316a44fa84fd13d916a62d49691138916a62d4969112f516a62fa85a89acb03fca144c0982ce5bac07680ef2dea039c01b9019034a406c04383011a8e00841ab83b91eba0cac604842b07713586a27855c80cf00ac08680669abb00c474f8cf51e4637a410883fb024a45621a6cf2b069a3c6a6aac697090a4b0c3368d129a8319cc33a8bfe9a6f27b44e489b92c9a46ba69ac9592a8d34c61f7842320fa01aa68ac30d1a05344e9fc80208b8f5bdc6e345c58b8a117c22b8efa8b8b3bf422d8f06882f116cb7143b781ba059c1db94b1082d0ede1db85c712b240642e28d551aae18ec6954d03806a0ffc8254c098dae0f661ec86c68b8f17140b396eb076e00dc80d85c707460d5c010805d00c60f9a2e3d2a52dfd171607796eb076e013c01b822925264cec2e287410b8e0ee4204822902ce431460496212bc24432604c1e1052e0ee4204859706da442c8878021012e0c2c09c95e1221a54546898c091a05344e6898d6107f2359a689c3fd07ee35aa604cc091a6e34bc6968d351a62334625d92b698135c3469e87851a821bec3c89137078e12ec66849598d2a1d0612c8740922f0a7c12c828e876f059c1db94b101ba105e0768d3a876f013c1db9175076a5bac1b68167006e165c2dc85ff0bfa16bc2da80dd2e0e068c0738d7909de4a148a48d15082e35b46b28d5d07e642ec3c3879b084602ac689441784b2105c4ac970b2749105e277829704b20a3c338891700425c2c5f793d713ce299c604861f082e37ac5d0441785b2025cb768416a7af115469f4d1589de4f5c2948d14a7af5c3c6b64d79ae0e03740b385fd0b7209640d190c50b6a16bc1da96eb006e4f5cb89805d04025c24b8585151af15c4eb838167076a5bac01b971187ce578603196ed00414f5e9eb93c91f3d4f5eaf0803700425bb49eb570f8a56344ab83c0dd0b6a406c80c83b52e0d5c361a58d3eae175c143375709a68e43026bccd6f1a6a18f46bc57079a9e34ac31e8d56ae0b110401056ed864e533a687c6fd0e021e1c3cf834b084635942978d0e81975bb406557039d42370c6c98ce50a5e4c22b80c4910936299ab7fc69502ce172c2ba8020add7059c91080372dd55bf61508300adf70b3481156f987e20fd41f78f24adef55c475356f59f4a54d490156f387fe589c06756f19a9e116c77c56ef942e08f452456ed88b6589ab75c33900415ba689480952d91472e30091ca8aab157c09a8554adcf15b4b1188a4abaf5984207917aa05708b4aeb41cb82c6084c0e54d818af6075430b4d17aae2365a686d02b019934166828129024a3602682cd0502463432684d6e71a2e048c68456e7825204946c256e58c02507a839c67120e545d61d391750b76007c0288081034d5b8e9e59161a2c244e2967c061259d3ef602b8fbcadc3115c0ca56df87de02acb2290a4adbb04e415b8104adb7030420496292169433e03f809308651e56867830902aa1e529f0cfdf27c246c27b2cf5b1eca4d0ab6cc49d09362af2b2ad65500a15b5e01b8020adab10f424146039bee180c77755179dee)) (q (ReplayFast.packedGroup 6 0x17642c04cb7805a315627a87a7269e23da4a6c66d2e0a24b60ee82c2922f19bc15d92108e2319f433f88b28e1b0b1c16489948dbf3e2c30b4417882e32fc9cd8f288b7f19ac333866d0ba2503caee45b98c1a17422d4c2c70592261a20bcdd12abe32da1dbcfad23690dce2b881670b1d0d36a1e8ad309222b221a5cef31db60ff476d8dd71dd235244a68c9c850327bc27e89e684a7017c9854215896e2ef47774201ac96388c72785ed14ad03d660e84f3184503961fa840107f63cea038d2f30681003e0b3800f00a25954040920d00e21a5403d803704b244c401040e386e657a2067d11d2b1901c6007805102ce02ec038807b2caa020490685bf04b21a5494896d71f461b7c1f340cb9e3e3cbc1b78f4480e73cb47a183791e9901c60b3800f2caa0144040920d0d2a165c05d8099010601fc03d8f932d724a4401b96ff0b5e01c407a80cb091603746aa80cf01c6039410080730c7a34b2039c0730c7a332a100ccd300e6357a072c3f106ee09bcab8845b122e0d3c3c3879b0846122c290851d19b201cc6f240e380f6122c6aa86950b2e09bc04c808300fe03946888de319ae37d422d830d06e201541ff89171a063ccc6f98d091b06147470e8f6101c64a7a072c07b0916355434a859704de0264041807f0402039428e8f6101c6085422d95ff0e321e3414083ff25f2094a140cf1b06e20d3210ac5971ae233346ad805506e234540918d4f2c66341a072c48b0aba039422a83fd179624b41b882531ab5080613785210a521474072cd6f1e9633ec22d83ff00aa094a067c00f00a202ec0678f2b006e0204906807b02ce5954b7f85af04020fec79180e51df1080601b800f00a20204906807b02ce5954b7f80cb01ba02ec0678d632d7237a4092929119ea015403885af0d2a09bc04c82530e1a36b4b7880ed050234d2067c00f25223e4c0678cf70c7a3392067c0cf01ba03b469f40cf801e3e4cb5c80cf1bda18f46e140cf819e03b476e40cf801e014404c8071024a00c402a83f50e061be400781672caa0144040920d0d2a00dc03d96ff0b5e03d407680cf03c244e476340cb819603b40778ed68197003c0288081241a00dc03d81672caa5bfc34a80f5019600fc07680ef275503d62c596ce8197003c94880cb01da03bc67740cb801e0144040920d0b2e01cc07780ed1d9901ce85d80730f0a15f437d90c503c244e2039c02b06de0c3485d959d066901c60078f9300e201cc065821101de3cc2065c0ef1d4101ce0078f9300e20144040920d006e01ec0b396552dfe16bc06780bb010601fcb5c929101ea059c24580c51aaa08540f0807700e65bfc2d786950b2e09bcb6682592bc25c2c083851f04023cac789838301950806245855d042235746c98e9d1d2a3a8c1c184bb179103d6038800f1f2603746b482111a5d03960b3800f2caa0144040920d0d2a0a0436f40e3891601ec12f970b1a2635845de4071806e059c00780510102483403d96552dfe16bc03880cf801e01440b3965504b24314040920d0d2a1b7c8da4071806e003c0288081241a01ec0b396550b2e01c407180cf01da03bc77840cf80ee01cc137845b019e1c643c6835106160082071c071001e0144040920d02ce595410080730d2a165c13780bb1f260844071845b2de60ddc1b896cd1d2d038e01b800f00a20204906807b02ce5954b7f85af0d2a02ec7c9929101c60a0470e96d70dbe0c741f340e3842203bc749407181c6084401b800f00a20204906807b02ce5954b7f85af0d2a3e4c06e8d2b050201c2071c00f1f26039469c80e31d1d03960f0807701ca03d4ab980e31d8903d61a5800f00a20204906803700f6059cb2a96ff0b5e1a542cb80bb01325ae49488d7119a6355c1bb8e1d2dae0c2c18e8d0f226e357a072c0e501ea352a1a5cd772ae63c22100c00f00a20204ac7920c801f059c01b836d2dd60edc06280ef009e03b42d483b522ea003c105807300ee483494985970b7217f42d785b504de4314134895919a234d420b805d040207fc7c6830b2dda1c4410a845b2c4a0d2a10acc551d4e08547344c55841a084473d47118e2233a4750820d1cf11c463c48fbf207236ca20bc03702ce03b42d49175001e082c90692930b7216bc2da85fd04d20edc06289591a6a0db4077804f076a334486281e104de165c03b807301ce5bac62a8ce101963cc47908d0122c233a2065c417018640e406587111e2633dc37d9138882f36bc6d5841719a9338603b8073042a084468b8ce11a6e116cb794d379b2658846c54ce1818640e406587110e261bec39897032c42338489c8e749a2f345c81c87190e261e343988ce92e06588473c4d359ada387268bcd972c42363a674d0bb2aae3c52668c26f0b2e01dc03981671c3a35b468b8215042233a4b108e9f1d5233446ca4d179b623d1c6688f2a99d339fc6c68e7719a3030c0654c55801e082c906929302ce00dcaf04917825a117cb1295768b8f030c22f8d36801f059c2d4800f296216d42d7901b05020a1c038c6df0c29003e1db80c5001e34d490b400f8b520ed407385c722ea0edc06280ed06da01c42da895920323af40078edd0c7a3a12007c3f3025a117c668800e80e316a48ba83b70b8e04b41da80ed01de039cb75836d02ce315490181a7290609bc048891700e20fcc674845f001e033c05680ab0e32) (q (ReplayFast.packedGroup 6 0x1a7c2eb81b510ee177c961855b110912be25282cd0dc5112e25282cd0dc63d6a18ac0f305da0c542488f5b10021e8c50c802c862b03cc248814709624afc046808b05ca3a4a0a3c0f305da00542528147062a139c135844b092248b4af1444b98be00f401c9285258613bc66692af247e55a218ac4a5059a0c520a3c23f107103ce1768015095e0a9400a84a510c60b3429b8147028603cc225893b011a01f401e803b0072221c12881931a4238ac22d8e2e828f14dc2528863002a0034046807d007a00ec01c8037110e09440c98db51a4238ac6398149028e03c41358e2f1bfa116c8f195628a6f176425244af894a14dc25785d9847e221a257c4a50a6e218c1668963002a023403e803b006e221c128826b036a17f44ae861f2ad61dbc175444b894a00f401c928509de4e5a18ac48b09623d6c016880b02923f32176c01505da003422584ef2a060c54258803d006e12ba225c315096200f401b844b116614dc45e84afab8e19f442085d70d3e10ac40087a3007a00dc1dd832d1162139c2574537854a0052225c31509620054176803d00724b0c666933f11750c56458844b005a00542468a190f52202418a82ec88971294016800d2a0613bc3d388bd1162138c24d87cf29d62102176c2a51179011601e80390956538200ac2ed094a0054225802d008a245448c867d2d5220243e8884d02921764a75404588960114045807d02ba14e2225c0370072011425880f70286129400a82ed109a0b343f985d7104d0056176801512450bb60228015094a00f401c8037089614dc25880f70286218c16684e705da10e421b89471276142494242ed85da00f401b876f0f46113419694548a6f005401684a5089601144318f9d25ce0b3429c82ed251a24ea225c44b005a12940228039006e12c407b81430a6e1c4402284b1006e00e407b8717094a022c01e8039059a0b144278845250a096c28496991f411c5e0a18045094a00f401d8039006e1c5c69d8eb91c6e323c3f985d7036e566c1e08ce7222e2adc7604827807a00dcae34537806e00e4022844b005a12c407b8143094a21ac29b8711109e24d4166936a8e23124418a880110161e8c3bb8fff2bc5112e252804509c6126c2258143029214e4413884e8897112c24d8521008a20bc959867720de176601e8f9d1b9a00e4685845f1095112e24d8521008a4d242ec882f0e22112c425c4a5007a00ec01c80371f3a213c6858dcd1b6e316c1668c61212120be24d84e3007a00e494284ef248917669a484a5008a050c0a4884f0a7300e401b84ab01ed112e388906e848700f401c803718a2117c6494045802a12942258243269a0034417803d007600e401b92ed11aa00b4a6684e30f9e212c0a494eb1a1637346db8c5b0bb214e41fe812d061a009c45780a700892356976934d111f003401c803701ee122c253884b11fe139c413d3290629176600689550bb21afc165888f0a6e44ac0c4890b02f6418c48345d9801a00f401d82ed251e1dc42eb880327aa1a8433d890a848717640a184a5002a4d34006886b109623fc12182cd230117660a18015269a003425288af10960b34986848b104d112e00a844b269a4bb44aa80390076403400694a9109623fc24bc4e711d1112e0068039006e125c483844b01ee00344578143002a4d3433f84a510960b342ec9091104f090c8f084ef2cf91766116800d10de235411c8189111d112e9768015269a0034457867f09161a8440087a308964c7421b802d094e23fa24bc57d011a022c00c834105ca3ada121c243093a125c48a424391fe124447d4015a5ea005447082430bb2175c252800d120e187c4769343104e1b94a33864891db00f401d86250c4e31c4485481d8c4a207a00ac08d01160b94252808f00fa20741288631001a0052470c24326e1236e34686b491ab00ec01b949e848712942ec85ff011a022c172808f0c6201f4128836d002b00f401d80371d023b1475c8c8f1c6e08fc11b8243002917662ec941f011601f401b84b522851766046808b05ca00342ec803d0076241c40e8ec32aea242a2ecc8d5001a242c2ec8ec291ab00f401d889a90d700eca6a9468905b56348b84503a5b219a48d844af89224b82252c8d5094a12bc65b84ab11c112be01684af18aa2382257c03d0072478496184ef25ae3344a8244a591aa12bc47084a3094912be46a84b111b612bc47b808f011a00f401c895110d6140c2cb86270c623cc422f8d768a07140c282867911e220b43128cd490d7235401b85d708565812416c03d007220b46ba845f1e5d20b647886a1100e1b9446a882d007a00ec01b85fd11da21ac30f93310c8e090420c83bb065a3dd46158cd7837231ea66ac4ef011a022c01e803b007215cc2ea869505ca334e2e28d5092a3236c257919711ed12be46a808f011a00f401d8039202212bc4788631094a1a0431388e11e6235dc731845f0b3e334c7a748db91aa023c046803d0072122c25288e111b623dc8088cd511e218c422a845712a1236e24584a511c2124446d4cd58916129447088d5011e023480888f10c6233542f1886a99ab189c341803d0072334c79b845b1af5334e30088ed23d221aa252c8d5007a00e48f092c309de334447b84a50da243642eb860110d623c491e88ec99a3333499f88f0999b00f401d855b26b6175c9624ccb8ac6) (ReplayFast.packedGroup 6 0x3fc8b74ab79336138458847a7abe21e9c59f49cf81023e5a4e6c0b304a1258e334866d2d8125764eb84911399056e0ad855e929b19f4839400d801a25324aac00d259d094e006825292a300346b64947801a5c2a49dc00d2e0924d60068d1292630034af04929801a5c223cac00d0f29248e0068ffc923f00349654919801a5a0248ac00d2d292446006969a92170034b4e4907801a4d1a47fc00d1a8d23ee006944491ef0034a2148f1801a5842476c00d2b7523a600695b291c30034a4d48d5801a461a45ec00d18c522ee0068c0c91670034a9948b1801a31f2457c00d2529223e0069408910f00348884885801a524243fc00d289521de006948e885b00342164873801a4f12437c00d234521ae006927e90d300348554863801a47e242ec00d23b1213e0069166909b0034887484b801a42e2422c00d1f1921060068f7e907300347c14097801a025a214c00d085100860068020906b00347ae482f811e45ea413c67d092245b23ecd5ed13760b3c55347cf9f5a17523d3c2c5059226ea32fc3d109d64f047ef45e789ce138c4e845d9820a13522e3d1d10cae338a2e2c2592d3d156e97d8bda8a730a5c3ec45378ae653a21dec4df139d0d2e0e38616821f13c43ea88350f42043c9ed43458bd22e42156c2c510021d8c9ac82ac85ff05ec13c42fd86823f7a17cc3d12cbe18642b990fe848746c433484eb07a2597c90084d4836f0034b8295250041023e00690da811708f4504403da3de502c9f44039838e599a01bc02701463322016c2cd09c24fd200ac2b90215003600a8039001a0a8c2e2400d8072003401b8015096a1c12006c00d00720054151803704da1e9c2778345259a00b201bc01500720a8c01c85c5006e12d400a8feb00721e9c9b0802c806f00e42e287a7005a00547f58fa7006e13d4045403780721e9c016803d006e4b6c300858b159a4b32045c015007210c47f5893502f654844984067886e4672022c18924cd00ee15086d524a900e601d9485002a0a8401d8045110e019c045802d08323194439849b007212ac43b867d234a13d42984039807a00e401b83bf01ee0cb40a18c44811700b420c8039006e175c1d985d9011603dc63288730286126c98c40678ab6019a022c04521ae0052045c6772566023a022c037007a019c12183c10bae00b4045803b002a00e4439849b09c60a8407b81b702864a1402284ef011e3f52121c067095600ec43b808b0cfa019c121832d091600b401d8c6510e614dc3d488090d3a0cfc2f4887e8487122c0458067007a00dc1de84ab036f175c016803b10e621dc33e869d1002051e3d18a18811f19fc434408d9dae39042d08ef0811700ec443407d8d8a0c22033d4850077019c9a6803b00ce00540ac92ed0bb2223a01dc067005a00ec9c696a925da20042718437286100ee033948900ce005401e803b00720034a66807d115e0a6c8069585237d01f601694cd1eb61ffc3ac88010f464bb42718449086a197cac2867f001a00f401c84890d26242c0c9827480cf01f4255848b00ce156c045808d232d022e03e855b028e00b4428892280fb156c03e882f007a00e49428067011e022cae2408d89d624a203ec015054200dc01c80f7002a00ec01b94b705ee3afa033c0370076005403386c705fa0bfc29c855b105e03aca5b4067802a0a84121855b0a7220e4363855b105e209c045855b011e1474016803b006e179c0db81b300ce51ec1d9932080cf022c2ad808f002a1474016836d011a01f401d803900de0be4b10824f051645c40f08189020a341403383b30c0a165c2e3834b1a1614ac6a145c78116041467887ce869700f475c8d9907fa171a033c01505d200f401c8037069635241d480668bcf00ec6db80a3007a38ec01c8d23006e57dc8e08e4307660ea449d83fd1c8a38e42f391569073023c045803b0a3a3edc13681050cda134c4948e43035e385a121c8390a72156c0168015011e022c01b851d0542316c64d852b048520e6075855b0a7220bc01b801505423262417d38d2b31090e29c855b011e022c28e81430a72209c07892d3048624ec96a85f5006e0ecc64e4827802a00e401b95608a7300f401c853925090d1601e8039068914e629c8045802a00ec01c829b201a011229cc55b011e022c28d843d09de00b400a80390956430415092d70a7219dc0a1882720de4bbc48f4827802a00ec01b88bd12c6064c71b82f728ca322a3e7c86316c6210238bc2c922c91c461648fe48dc7064c2f18c8a8ab7156c2ecc2a10029156e258855a8b8b12cc2adc015007200dc0ac80f68a6f4e3497044af847e4cc2252c77729710c560d78d2081e7030c25c810080333c2c726859f1e01005600a8297002a00340798019054a244200cc0f3001a22bc252869b011a01f401d803710de0944abc823f0ffe202c7b1877700320c540da860b26f215ac00688af011a022c01e803b00724d6c1728e9111fd0066006886f0bea19fc34d803d007600dc00c89070682183430f8e9b1d4a38cc64691cf07e2064cad24315894a0624a5c945c85db17146a940f381e60bb400a84a5109a21cc18a823f059a112e3719578862b0a944914147896a12ac49d40f385da00f401c80f3028e0c54225884f09564a1496184ef199a4cfc42e444b8896122c33f8015011a01f401e803b007200dc1358251095e)))) (q (q (ReplayFast.packedGroup 6 0x34169ce8c149a07036c145417782ee1862680d34b01ed33ee12c907e99eb01fca0649af859a26ba678c14912e9232e465882299df511c5fb4a5994b2125452e4ce985b60b7404b4ce585962a7a671c51d0276135a670c9af09fa26c266cc4eb19ab24ec26845cf8b9e173420894f095ab13d456a4cd1a2020f92666c2cd1305332633484730b95137633c84dd09e63f5a65bc66908ee4f52638c4052d3d18fe0a0809682b710a40ad80968a1b097c168933726e500b62f4869b2ace1a6c31f802d0402035c91085d721820d6c334934527aa143c28681a3012e10a402794f697a70ce41f2498585922612413c239210100b6ab4802d0c7e1a6c10084d38daa05645e9446589d2157c2ac850b085100b62fa8a690bea29144e5867108ca29c427084fd104e28d412f802d01f217d433891eb09a500b627e843b09c24794319802c904f0b344c244d3a372284a232c63f0bea272c91084e914be096423281a1004211048d64465852e09642738437092217d434a86712442175c1468291018a034c23284ef09a63edc4138c711c6a284a269d14d05c6134c11586690b99323627384df13e131ce34a821d043e4492483c2c5120d31c60c188f6985b13d43388c2c920f463440587771ece18ec175470b8c4a3d9a31fcb0d0bea25ec14b89072ad217d49108fb718e62914638863f0c821c2c63ec49b14bd31ce34a825f05a24dcc5b6828f02d24cd447f894698e317d452282cd18e123de49d88f6985b5464616878e98e3462452f4c2d8c7e18cc9aa4c0d89ea12546164907920e2c342fa8a1314be28d416386212311241e6388b0d24420964a8d95691396060c34a8573120e251c6064c71961a272c2fa8a5f148a28d40a4849b1b7130362fa8a3514d230345384c63ab6e139c4fb4bd984b20a5c5e4c84504d92c362fa8a76939717d44bd495d859a55aa1a2c2010689241e483939890bb10fc47d4345855a0d1412d906d0ffe3d8c42e9553161a19e483582a102f656bc8e18f768bcf179c4ae89ca977f0f54b304b4f84b641aa42ed06d10022c3415683450ce2187c42e878f09b62d3c5df89d522d613945ee485d961a187c8368801055a0d145a790d710ba2efe0eb91932a12442c316862f221a221c1e788ba90bb075c8c986c117ba2f1412d91712332126c8e395f505a621745eb832d0792090a5a7c8070dca20043eb862723e240ac9984b0d84022c32588c88711752c368368801055a2c445869553178655ac4e94b1196222afc16789d296230ab48368b0da9fe2f8445a95088b5319043199382868b0ab45888b8d068a187c4dd8b0d0fb241dc2708b8920da1ffc7b190af030216a2588c201055a2c44836880b0eee42bc3128803100219c430f8627177e1b04175823d047e1b04af78b4f2ad6292a5dfd1eb1b7a261c5a7d50913a92c464e982cd040241b4857880b0c4a189c3bb8be105d6542411e8abe961b41b43ff8f63215e06043129509171d274616493a709e603fc7b68822935713a48b5495d8bce13945e04809979213cc27e8bca8903121c240835f1cc9169e07f84e12465156e36a9256855b0ab42d3855b16322d6c34288090ed226aa404c82b0d96060431296c317c9156e10085a7055a202433c8b4f0ab62c344d5876910561b2c0c086252d862f122adc2ad0b4e20245a788a90922156c58886790c3e25743b4882b0d861b2c0c084e70c4a2efa4aec49b20be03e44ae84e720ed25764ae94cb13a12c462458b1316222c3a2adc48b055a156c5e68b1189d22c425a7c48b169e525c24884e916a22c46a658509227e217c8a68321090d202640486a310021d8c5888bd9161a55ec99c81c7178a15ccb2f4bd99ed2189435188010c3e4ce4ab58bbfad862752588c763162a26ae82f957b133703e40e396ae90132d5c5a789ab0c3e139c92445a98c4a16a22d3c5a716b60b244eb45a7aafe1e9c15685a70592272c34e848b12ba126c4e884e90daa14249bb469d9ed24fdc32fc62509de140a2d3c7a70d821afc5ab8b4f191a1a8c40088091fda471c3e886d5065a169c5aa45a9ad862e3a2d3c6c11fbe4f8432f866908124b62156c2ad16b6275c1648bd8855b08042d483bd055a22a434e8c631336169c5888bbf18e6272a588c67904aa0ef430f88111ec6414c0c086cb2af618940e38b112b1e2f5a588c3bd10223d8c21c91c31ef5169e2458bc317aa274c2ad89850daa13bc0ac85a693370ab42d4869d077a318c24588a9161a2c4c58a8b11133631f436a861f08720a840ac9165061213bc57d8ead0ab21574049964698c72d5c55bc61f20ed1a761de8ab70cfe1a748bc86a310021d8c82f861f18c51a76ad38b568b5355fc156869d091632342d482c91396257497f89d10daa31c2646c48b169e525c4d584910daa0b3c5a88a9718e30a840ac803b06122bec12480930a1e58a4af9469d855a1a7416493f721ae553234ecc710cfe1a7440087a3169e1f545a94c7195e20b244cd4ab7962a2adc6384c7d80762c4a156c2010559318e9ac8bd4855b1e9c5ec83bd0f4e22a483688010f1e187c15643bd877a318c4e542ad971a2d5c58a8bd504aa0ab25ecc8a9178e2f8c58c8b5b17b2275c1de8c738c3e38a2638c61f249125764ae89ca98c7139c2708bbe98c318b4317809698bf13f48cb47cf8f9e456a62ac673247131168988820981b) (ReplayFast.packedGroup 6 0x40c20f3cdff19ba079c7124c799ca631e41bb8c769ca70dfc1c88e5298f731ec72a837b1cb531fe7428e8306ea31fa7d1c2a11e453cee79d860c9f3b365c1824f9785421c147d384310312181a7c6c7b10681368e1648da29f070a8412c90c51eff03841484f7b863209ca7b7c5b72d3d3db677e90cf203a10ca7b4c2a10ab65bf425b8d969e770a8479d4f5b9eb615727aed0e304b6251a7adc4e9289d3cb66cb8f2d06013d3e0ac84b7177a3d2e1508eee9e8f1014b644f43a2563cfe7db80e700a23cf6040807f01720b9cb7e4f3b84da09742ca833d2442008279bd1311f6a5a7a797c5b722613cb63ee931a9e4b22bc18d818706813c8e3698eb085ef1b4c17b8f23200a365a791c607030e062410e824f00f60084972806f0b12162c35482690cde0c9c1f34f1ba93a293278acc8306de32122a7c0a3029d105e2a78416996b151465a48358cd2199441a4eab9d563c541c9838519213c5664e83871da13c3660884fd183935ae6b58f0c9e0f49947839301192d3c3664e8ee906f63b6a2f0c5f70bc22a0264ccc991d993c2e27384df13e93b2e150855b1ec212cc7c98eca9e135b2499983089e0f4b741b78c909dfb02548284eeb81d603bc18496db0bc93b7e34593809d970a840ac8d9700753ac6073922e993332641ba8ed6926f10dc49b919c9d573ba464b838d1d95160633a87fb0f960cbc2c0865b23a13a9e5cc849117453a964bb84df12e536ae4de84e1172932366d58b9293bf32345f884e113bd3a8e4fc84e1182d3a8612f8dfb10ed23868d688ff11c1353e33e849522f1339621f8ce51a9d371658f84e7134936f691b8189256a35dc1364997932e36f24c0c9811b893a7e30f895c9cf3139c73c4ce591f6182a557caaf058a33926c8cff51b221fca74ec0ab084505e60c4923704b6244446a833d0042074c101820702f202ccaa14e9b8cd609742c98e93867a0082748c4b126760cfc9d6842b2ce654fc82d83ba9cff029c0234e7ba52245041044e7989be270273bc189246e4ad4136833b110939d60ab8465289d39a69b182c29aef0cf4442486f9a9e21044374595a11e1652557cd77155d398e165898e9ca30cf485e4e4f910a09b2726c23b155538ce07d82b09c57406caa391709c5306cc7404e238dae3fb270ec2cd059626224cbc2cd058a265a4c0c2cd059626026f4c09b1bd131ce10d8c72868b1a6c1a24cc98d263322231c68308c537963408de49217006c4854dcf8156373a700c0a322a932c62fe8cb0802b04e400a4ccb8c3e332a6fec31d088537ee27595549a9f15bc6a74d418ce235026fac2832c3909de341827681f7015c07d4df38572562a48cc693123137c6017902090f700bc43d4def882a5742476c05d11d922ce87188b2925717b44954de9805654326f2c5ed23d1378e21e90d09bb7049c700471582561c526e8c4eb22c5373e1f890c69b8f0964a594d159a2a5232488d237122123a69e388e891774f1c45d4db59da23b6c1b78ee89a2b524cb6c849f1591276668a849b092a27624d7cedf135e36d26e2c999059e2a0a6e1d6a31385370655582cf137d36f657782c9133136e64e182c9168d36d676f8b429b672aa416789bc92c719944b14db18d2619ac442835f0ba936be913843d11f526764ce84e709be26824cecb1b09c226726d6c383283536ae27389be9aaf355c4b682cf14092d262fa8a2293ef27dc1678ae2936b36ac4da82cd169136ae16282c9138936362518d8c95f7050457d4da3887613f48b24d97ac3a03da6caca0b047a28f26c9d2210bae16fc1ab88849b23050c27791489b1f1b5483c4d8d887a14249be4d8b9b16138c27389f89b172fe427289e08b4f0b242d34d8589564df26c1c67d0cfe2c9a6bfd1712bea0b92682d3511a0935f675e8ebb1d82366438a8ce69af7040c6bd84d50cda0afa6bdc10309ad054e0a991489adf096c5e44d6386b612ac6b7866d199b035415f928495432a846664cefa6ea33ba551d67109e64c7a4dbc9911ac627124c9c9b713260b2455149b7859e0b1c4db4a07940e25bc1658968938f35ec4c982cb138d35ee16682cf15652c8659a849b164135e609c81049aef0b1c5a34d71828204f42434d6f8d260d6c8614d5b9ab62c74272899c9adb19c433c9234906b4f9c41a4d5f85aa45c2658c6932cf1318eadb8c6317ed31966af8c6514b93296312957c8b4720447b18ff50a52408a2a7c5a30a9e32941c28cb09ad7525464b83811da9359e8f388229ac70b3c5584d618cf21b2a6afc4e709c625e2503c2cf059a281a6aec4e922c5356e27393849aaf0b24163896895430b141658aa09aab23fc2e64d538b7e0d7c4424d5181d603c41824d4f867a16326a3c06d07d1350e0d0828c9a7f15ac9588319276530b62728c2c909705642ad83050ab2212c2af4d3785ae0a2a54ac5f50bbe2a5453c402d9a6e34fc016833f1a6e34fc01685d7287e175c016858d0ade348269fc5f31ca134e62fa8a59ae02296269bc02d0ad648842eb858d25e60cf44204d359a264542697d2172cd534b655682cf138134ae06982dd0515348691088409a2f2d7424a8b609a2b4da44ee4d13908215bc4474d11a442175c437c595067a21ba687d1a914d53426041809302b9264616582cd1321341e00783be999b2ac41638b48952b126c53049839306333416482cf1529)) (q (ReplayFast.packedGroup 6 0x182c150835d240651ec732922100fa0c64420902c80fb0a841f3807d0312596c39c407d80fa32621aec60b1cca488415080451f6e09b4335825d28ea163401082ad06ba01f420bcf0908661b1405a83ea80fb0e141f280eb00f90d869108045042a0d7c1b083030542105c1348cc5205a16e48678f0908664ccc362808106020b9c422818b1fa236bc08345b984d20d7c422860d218a062ca3d816d1932580c1c24417808a0d7c1944303842a3d1c91083031cca105c03783e7063240b41b281892785105e73282a1008a09b4335825d28ea00841ae96c907ce07f430d4303842a0a84022835f065209a41818183197d0c0e13488ff11f6580c23b830301ed0ca61508e4e8613162c3044215a44216e4305886f1aa248842dc860b05420ca44168341108a248420b854501d6329c18483012cb656ac10a4ca7a7865b22416c0450cc60a843d88cb51abe20b46fd8f6d1f12329c1804d5f8c16480c1508cb528f635ac64c4cb58f62198c123848983f63cba194c2a11aa209a491085b90c16480c0229101065200844918845087a1224a3d8c990a8a105c07590cf0602041c7e88f6c89134f0c7c582148653440421f929b0f6232d42448d5f06121b1419495bd07d5357e037966907cd354691085b9054201147db826d0cda199c65a8489110a37ec6a8830102823bf428d4d51945e333a2dcc0450d260a846af8d51030e05b40b385b89abf09b479d85be9aa309a465f4ca984d244c2194cfaf11e219bc491832907c91226654848899fb438c6b74cb581d6036c2424ca981c211fa653c0db01d6121a644c69311fe1752641cc8919060e2c1c88e969907321c1c18c829913381464445ad9ef60d021c4c5ad2c050e166548385072a0e241c78ca68a8b52842a28cfd196933feb0185d0998b061c65fc85d004132ee73292a7236932b61c3837b1d2920b68bd882d2bae439a654c38519520e2c1c18cbe995332b41c88f1899330d1452b4c51880a10ca1c2cca918a20e141c38cc498a332ec1c68f4492430d1452b8ac317c6267c5f2491f9f5a47dc8da48dbaa8e5a94a85415182a231d239cc06f20c11b7e36988da8c3b145436f42fb85f632622cfcfad276218721e9c3d30b3a167c76e43d39c76166c723407385423ac2022c04505420f4c7a18fa305424a441748eb12d723e4c00780510d8a1b5403d80bb19ea12dc5de8715040244740c38021063206dc36f80730be64e9238acf4d27a233fc7578f451cc237e409383f300aa083c0198e5287a701147d182a10c1a182c1e9951b211e3edc0738f3d1f210f4e17b924b008a3e8c1508eb100a23e6c0c3858b0d8a1b5467a84b7177a06dc36f8ee51dae0dbc76642159c4201844378ff6810b3fdc7104045808a0a8404283d322a2080486b821487a7011479d8085808a41ac12e8667054249c4042860724420c9e7499648810b0114150906b0cce49c433580851f5a16cc30a4085808a1c143698d5101d6387c10e906b04ba546c8eb82a11f6e35e476586670cd619b42ea96db0c5a44d417389e9010a078401083cf0c3613640fe83271e36202470b8c9b035e390a193d06b04ba546c6a891d701c20a84775832718b232546248c9b18a20f4c64b43278146054470990450e72379a0a8ce3b06f638fa022c04521c60544437832687a7030c0868714864f011487182a1011e096cad78d5f0586597c08341518542054217bcfad0b6646d20a8c2f70c1638342c48187008a096c8718021064e076c48f815502a2025c31683d30c29247e0228e0d030e162417b860b21c600844908189123e3cb2490c25b299e1a544a89372923f38bc17bc0451c1a16242fd8ea903b61b4c2c5818721c6008417b80eb02aa054435a80970cca0f4c48f832a85ef38342fd892105ee387a754d1712a160b4cb2c4e0d808a096c3068607054615cc34695af0cde45c46af82c32296090c08340458542011236fc8091dd90c0e05e94e6808b0c0c36f8045030e447479290fb236a380e11281de8dbf380c18186df04023d3a701c2a11d520c0c36f8e030ab62ef470682011e95380e75483030dbe380c706d24b10dd380e8fa8e031e5a43140c5801f0af63834a5f8f2facb23882701d1f50306091c1248e031e3f38847c596590af23ed2701ce2104d2442c701862d0b7a2384b14827305593aa618186df1c5f435c25b4e218c2e1864031808e9c1b1a549d946df85463e9c9389273053a198c07589211c3e3bf48fa86de88631884b464303860618340c481872496182c01082692d260c9e87d950b064e16aa181ce0d08620a8c36983030266388480186b50cc61a3477e82e721ce088c30b4e2181d63832218c0bd23ea3884218860c9c4306247104431817a03ac2188f970c0e388688d950a9c3f0a8c36983089c1b0a8470683092dfa1b4c306860b1ed2061c0c482d71262077c87d4e0d854247d47068e1f0c1a182c87d8187031224c47964e1f8542248421882f69c1b47d41508e0d0c1a182c25b90fb030e062436a893113d138368fa82a10da6248435482f704d215cc2fd866f1c063e0c4f44e038ae6442c42283270c3532a678f8f17072632a266bc2a32b8649c2637ccd725d231bc0d98e0c99af38bc66b8e029c2b31bc710837b1c3d38167028ea89a1f29e46878a609c27384c1bd8e149cb755bc797963a9cab162c7c64e53813a) (q (ReplayFast.packedGroup 6 0x364a7d1c25b1f453ec62fd960880fb15e403e49518cda2542616c683185900de0178036900b0b244024cd980f63362095c12b2bf93dee16296ac8a471b0429145a98d7e16a20dbcf7b036d3ea604a96e69f47017cb694f978d064ea2476c0b311d93e4e15f851c8ab70a842ad4f9183ae45ecafa8c611e5d3e260228d9320d53e0e0c6945e9ef7017c03184d49edb1b5425393769d5b0944a278eac9ed322bc66a4d31814234c27a7c62529e91d7e04a875e9e9b065c63b8c6a9e572db49b992171e5539d690e8e75049d3cae99a828a833f067c79744dd883e137278cc159229116462fe85908bb30f4496c84eb2cc2229420a80930bb139660eb8e5896a756a48794b119c2238dc0d68e8095e70f4496c88a52c1e1024b634af1875e12da2d8c8db2d890abe15792370b6223542c945b1855e59fc8a8856d15e2236c91b869b1e32163c91b96c5004222bc7e385b123692bc634d8f2a9533076458842afacfe0aba515c1a124ea4dfca3b80d3231525beab5896e855f492c157825b0d3615b4b24915111b614cc457802110d646d418e85ab0c150abe1578045067e0a848e942afac920cfc196856d1306344483688010ffe202c3b187a31ec61ddc1578a2b15322bcc24e8aff15e2209c5424af3a0da202c3bb8a9910021e8c2b68447215e189496c8b031516209c57a4a9996022a1c4138af29457260c2b69649065a0cfc688906d10021d8c3d187ff1ec60abc5158a99093a42bc312861725b2071cabd932f16a52a664c1856d145641b4405877710021e8c3b18447215e189430b92d9038e55ec54e94b9168928ae836880b0eee20043b190af0c4a185c0e3957b16824f4c54c42af8cf21b2c312861725b2071c515957b055e3d344b54a2b945a28ac518849d088d3d3607f8a1e9e97535c7084f4783aa396278acf152ddd3d1611c893e9e87052453c4f3f82e6235404381a69e7b23544a343c181ce0f0279dd24b10825922795cf2b0b1d3c1603f8f049c9340fc0e54c77832e31dc0d68c8491d323a419c8e489e5b0b349b747cf8ae61f3a78ac23f1e2907c616581f1287252e2795d30f0c153ca63108f25847607ca791c6211d293c7e2f68a589e37096c7344f19a676221419e85949e2f298c2f68bfe9643492459090729e2b08ec55a4f1183262dda4b6c2c5059a25b2787ca390bda2e02785c5fd1c1d3c265b582c913cd3c0e5678ad9091a2b9a77ec6210c3e284a17bc5fd05ed3bee0be87148f2b0a843ca4eeb8352480ca764ed7a6da2ffa766c42d07cd3b2eb5f96489d6306a446d83729d5f308c4ff814917713a9675284e109ce296a52cca5914f629b42468a629d5321749d090729d2f27ec4f1848d13d93a5611d90ea9cf3175c88e45818bd61602701ce0313920b245a64db38c3e36ca3f6c6210fd93986a518cad995a3c5243fc87f1f51394e0eb8e689c93438c8b888e92bf6073c21690bc9c5f175c38a4e1f93fe13946114e1d97da2fd4a388bfa9c2f50943fc4e138cea2e62706c93b2baa51da702c42907750f561ea80209827304c600848d1849380e16682c513710126012804887ab24ec1ea45a58ac616926fcc41511492ba63108ae89313262427384e1158d379e25e8f5317d310e45f4499ba956266c7ab4d179a2e124424d8b6a9b6b0ecc1d78fde964319ec33f8b209b67188457149899312137c4c6485d8c42187c55844f990ba2ad442e84f89b57453c1e888a48fdb0b2c3f64da99cca437430a4d7d8c42187c57542098af608226b7ccf50bb1357ea45931a9abb15ccb1191f30c3535469af83ea8413023c10495ca9a0f44c47da94109a0736a469d8d99018635f2672c09526a5333621f93888b3716742cd8e48998b1994331832a998315e4b49807c8413023c3078087041132deaca95932b2d0df61be8377072232e21beccc106fe3caa071c2bf2be5032e065837d196e3c641bb8f108197032c0718f1706f23c3a65bc38306e23ca21eac3d5065532d61aa8ccc86a70c841a988a4994f3c2c5fa84e113c5328e73c8daa90bf129c284885e9933186c701861497cb1b1435a49219c3a36ca42ec2cf05962722416c08120791ce67818ca306f63bea34bc25b110a5a4c34b47158ce63ec20bbc365254e399404a81768e1b16d430b46978cd601f444245b9a3ea3c7a2d6c1df1e5d105e1ea8d5c8603340c18042098af238847da863080fb0f3c30d407386ae3f1c68385d0808b01f402286d500e50116150807d008a0824a8d8361801e59ea104c07d008a082479183612d7201440c3807b1e7a008412d8ce4841301f402282e90b5a3c8c94882010c1a01cc362820902f63e4c00781832d720144102830100f602ec79e90650042096c06e885d01de105c2dc91ed205a1c5477483831da116e6041807f0c1a080424390d3252e36d2104d2911f2608222d6c07d20b60d840288eb101761b147c683ec882f0d145f2952117c50d8679f807c860716b41c2407da1ae01147f5807c84c30f3c87d407d80fa546c13081890306011434b825922020c0c1b094d086070174181922a86c30964a1a802086bb442c65f4261808a01f4a8d826129a10c0e031807b0112591c1f3426180fa0964a8d82a1008a09848858cc484c30964a8d8045218a062c306937f196e098210ac70d2d4226e203ec21505420c0c1b0807d1cca101428c841680fb) (ReplayFast.packedGroup 6 0x405414845d58d2a4dfc14685d501a6415a373c01d068253922bbcd2b01a60a2ca3680f687bb37e430a436f879e00821abc3cf067215e4a0043538baa0e942e64305a05e0c12173c35706a509d69e18f8a82ef0f2c443414182820b9c111822b0c2d05ce33c91ce82af188c77d415381fe15da071c5e90d3609d41b780e304b6398c2b9857d20da20043ff8f6307ba3c6caa381530dae1b1c26d817302ae4d0c7fa96630c4a517c8668dc30c3e25320abd06d100619e47548dc3272a34b20a9c69b04ea0dbc2be80e304b6398c1ee8f1b03b6551c83687ff1ec615cc885817726863fd431284ef22b659940ab83cb0856054c04b43dd8ae6442c81f436f84ea038c2b9869b20da20043ff87bb1ec61f6c1b786d70d8e136c55b8a9b11e636e44d182c9168a10e4815436f8fb641b43ff8f6304ea038c2b9869b0afa0dbc4cb86e7059a0b149a18ff519c218941ee945e8dcf09d41b787db01c615cc34d857d215e4abc312958f2a8e517ca3989af059213f44e0436f8fb641b43ff8f630cf209d407185730d3615f41b790190dce4d0c7fa88b522fd1b9e5a28a290dce26a21b7c7db20da200413a869b01c615cc2be836f0fe642bc95788b582861894277915b2b1e551ca3196648fb7038c2b988b525b11b9e30f84e120e1038e13a80e32bb21b9c857436f8ce62c0c57789990c3e547a071c69b04ea19e434f88070fb6038c36b86c709b605cc58482750d36038c36b86c709b6187c590417384ea260455b40e384ea262c0b9842b06de096c25880e3020e3e821b7c1730856266c13a86790d3e1ffc7b189831b22266c33c869f10161ddc3ff8f632b0606045484173931619e434f87ff1ec605cc8718f1b03ba05dc9a18625199e00820bbc2751302267455b41738afa0d144cd869b04ea19e434f880b0eee1ffc7b1860513060b7c660817706de0bac7fa93431d8645fc77f83fd0c4a049c05481731c9627bc08b8c2b04d6386a1b7c2751306266c33c869f10161ddc55b86bd2b060dbc548499b931609d433c869f100e1f6c40087d70afa21744cd8ca320e62c265038e5d138d262e276898b15e52a6e4cb82cd058a59d49d389b293df3bfc2d08e4a82e706a490b81730c2d266e5848a8324be286a476c99b1f9a4b6245dc1d719565a2c03e805d10e622ec67288ec934727049d3899893174abc33491b290b74d0c32f8ff48f03075c6bf42758bd209d23acc5730486191e6fd965f08770754010442182f62d3a17cc4e72d750a063bc90a484eb41b440087d705f21afc825828105f209d416490d708421e0483687ff1ec620043dd869b0afa1d648858d7b0c8e55f48158625087610e4ac7954728be2d72323d10b1af60b2436086bf0c8e1b9e3128ccf1b020082323c04520da201c37286790eea303432384ef16d2149c3498b5f0dce19b46c246e78cde10d4373475985020be413a82c921ae10843c0906d0ffe3d8c40387db10021eec9268d7b0eb255f4815862708723f923accaf5146239745bb428185f209d416490d708421e0483688070fb61d6433585731ca60a023acc2f904ea0b2486b84210f021b0483688070fb620043dd869b0afa1d648858d7b16e642bc312915b2b1e0f0caa3945f26ae3c223acd0d7249a35ec140ca331f6a39745be427585f21afc83688010fae412c14090d708421e0483687ff1ec6201c3ed857d10b61d6488582748eb319e4b5e4275a0da1ffc3ac8f630cf21a6c4d08d7b136242bc12a90670c4a09d47c189e490b719e4b5e89a112ee39744f94281a1ae10843c0906d0ffe1d6440387db0cf21a6c2be89791346216c72e89f90ae635ec4d990af04aa189495782751f060a023c0c3d109d6490c12187810cd2458a3c0d65f2036075449d4421808a435c17c906d100615f44c58421059e0b243c0939520411e0686b901d153d10861b686bf20da200c4f78a9b272a15cc83688070dca1d1c400874f0fae19e434d857d131a25dc0649009047605f4312864f1eee070430b84210aca06340e3945f03e627949a48780953720043eb8803272a41124f7d06d100e1d1c40087d70d3615f44c78979208e08ec0be80c90ae60704312818d28be27ba4c5d22121ae0be435f906d10021f5c4c582cf05924144825901b25b210f43128c0d207e2a6a828d06d100e1f6c5468a11153e39745728573207d262e86b83d120da20043eb90512096406c96c843d0c4a30344c580c912e941464c78979208e0324312915aa097158433596b50b05411e4c7897924be27e2822c98d12ee497c4f94d7b83ae01f44398d7aa05755f47a792809af7075c8bb95d72326221a17cd0d7156e2fbc26d906d100e1f6c1e8924318ca356c72e8d8b0ae6456cb2f90190c4a57043ba8d7b03ba13bc815424383ae45cc17c8242a07f597c80d903183ba24ea815ccd918c1408654e901d9ffa3c6a80dd2d923621894a3c5019a0da20043b190af296a55ea731c1d72a1218bc6bf4dc39b865a8c7314fff83ae470a4f7c9ef2882279a7fec2a12b5d3f964f082c916c93f5ead78f1a9fab00b483b4fcd8c4a1da441593429f83129c243815701aa025a569c5f514691a8ea6486a2929b25345694e5d8c4e39727aac1c71ea90f76aa3958e86df41b440386e50fb6158c2ed93b506de0f727dac9a305922bda719c1c71c6539762ee8e5c8a6715ec2994d9384b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20043b18a91161e563ca8481c71eae2d42548c69b2cfe06244eccbd1149a2f342f783450c1a41b440386e513b218943138bcf0ae61a542e58fad22b5276630f85f50c9208fc460c045170d0f561ea88c091973854636839106ee31aa460ca4504762ac2179d2f101160bca45dc1d7222922564ec8e968b7f3ebc457427f8146013213dc22904fe53742da827b0b7d066601a805b07ee1c1a0bfcfc7124505860b0817f035a066243fc485090e10f47e446c990123bca28fcc9508e7326c25d8c5887bb11cc41043c98c3e385a149c2930792269a149c9a707ba2c2c591867507a2034458c82931f622cdc5898a930c4222521eec3d101a201121e4cb3b05262cdc1e8903f1a360f74364953923620f24277832d0a3e332c8328b3d0ae6456c4aa86931df60aec9df46c98c3e19cc81f87cb0fa61fec71a82c91526090c57e451fa1f6186c59d8573167a2a4499543c9aa7246c409d84ef07a223041e4965d1fbe4a0c59d8419016a025cb11954f16790f7621e8b23165613d42469387119620a419687d1230a3f7a149c3d109d6230428f85732cbe0f740b48cd50a3e0f441ee817b0ae6597c0e3915b0c4a588c460850b0d92318443f882300ca01b43a78a93059e0a4a28fc5330cd215b48d8851f167514ce27585d915e5147e30f86731a364724a29903f09de428416689ab16150f7681f83dd1c122cec339861f21ae2c2c16686c30ed21fec37288bb15fa3dc45138d4d0bda2cc493d80ff29890f7654990450c420b3c2b990d716160f7459d86731b763dcc0e386170c4a1fb42f68a2687bb38242768aef152615cc4608b0b047a0f741268cc104b6111428f85930a663a4a28fc25b1662138499d8b19144e17dc2b9817b030e0d7459584fd084a30fc15f851e884b188416784251fa752d47b94cc195264cec4608afd198221047e94e0989da45ac7044f698cba3d548e143dd87ba2bf40f083d1275a3ea47e943dd8ada0ba427488c107ba597cb2e81dd1ed10f7612d856d1182142c7d084cd229646d41ee90478b5621ba7e9cb190c420b1c8a896490bae0cb459186751fa62cdc589841f09c64e2c91d8d1b16613f4e5919649065a3f4c27389a69fa719d431082c7102e1ea47e98b2b2392536c5984fa9a1f63ea48f950458476289a81fc4e7164510961678e4a81a30cfcb24856d2676229487d8083084a03441f34147a70e051c411502f838e2aea815c6cb0cbe1b327d8c9a71c132c2c59184e71c1205e457e4e0983122c8c513823f1182420429d876f167a1e8c2b5933b25e63ec458c832d067a3f4c4428b2b0b620d726ddc17d144d1b26277850928a61b226a6cd1b0daa2c2c30f8a270bda08fc32487e71ec64724697d4530d95346e31286272d862cf223cc47908e63eba627cc4f28a234ca68cc8010ffe1eec7b1902a99db1a3c35b4c818b6647da04fc09f2d95067e90b819f1a5d31de42082691999319eaa393ce989f0fbc40c4c4d9f4609b2625c2b702151ab6387878308be0ff463386ac85db009c02394fb014636ea0cbc2ed032e312c0d68c7708b63132625cc6b08b6312a0cbc197037206cc68c4315847e08ec55442ed99da116c68d8315189d06f66a682ec837706ec64081bd1c113936272925a99430e146388544993f327c1bb8ca098d307c4506823d147d07c611f8e4c837f08e40f841bb837606fc6345021812a427a80dca3b26d6295215ec2bd043a35fa756c6730cea297a705d4bf1d59368603f9144990f0ddc6434ced98ee382a01eca3b007a2822098c097026204ccb364ceb98b236841bd8d9c989333ac624837b19d910262048630a033105485f4fcd9c760ff47214d45805a42ba102d18b2112081269bc5fb0d650f5611f823d14250b9e17383d4995723542c68187201a3f341ea8cab1a6e16b46a280db05ae5bf269bc5ad1b7234da806c18922553f966b28b809f9b17f4a9f82e72c3e46d27dad21729620af27c1c21d22513d462b780209a9f15c40c285928ba7353c2e984950c6a4e42795c4eb11411eae34087aa9e1315b45794d679ace1b2a77fc621142d3bee27583d122c534b61e68d2c9d9b1894754c56d25b1386e31085e30c4e386a72ec6012a69392e3108e1ba4364fea430c4f50a6221849954dc3a7da4472384c6270e1136e60b38d2e8e1b15cc7bc870c9b2313cc5ea4d85867a21da6a2d4bf0b7134b622090bd09d6530c2684bbf8af22efc7294d2b808a2664ac34ce18ce61c543fc865b0ac61e946008c13089133264bf82c9147123ce2eb956711e608020a9c4f302a603fc9144cab85a230ae79586950a1930368018b73896a01123edc2590fb61d025b4d1d10cb631524c7c683209d13ee27d8ac909ce263a5afc61f11292d7612c86912d663dfa590c5610c2d2c264288ba495df020c1e584272d8d0cae17383cf065528a6339861f14512ade92993e88b03187c2c048cb91964e1a514c6870c4e28a254dcfad1a8a0faa548d04d199528a627a90a092ab46c496c965f2a7233d409d8954935346c41e883dc93470f0c30d499d9fbe47ec941499b865a262a27dc4e309f5266606b90c1125206848064997a5065454b2f498b87a23f7c21288a50cd254e48d8813b298526066308616929b0ce403e83cf03fe074476643eda522014405d83ec91e7035c1ad90c1268a10f4b368f51199122d6b76915a8fb7) (ReplayFast.packedGroup 6 0x1bc4b1748a18eee3fea3efc5fb14011b9e3448627258d19ee99d80448cbf0a8c983804489f700b4957422d89f6136c11688a12b71179e42082ae8bb715b4b2f81dd036d08b61168d5b0d0a2fbc2ed8ff50cbe1b2a2edc22d1ab62094401957918c913eead0822d1ab62fbc3608c651ff61db47b1885a853b1ffc7b1900b0cbe3512116c22d053a1f7c631429d845a362c35e829d2b7200b433d869f100e1b949da841917de176c1968fde845b179c14e95b9005a2fbc35e822d18c6546c0bd86791eea3ddc1968561132d08b66328695053a56e40168bef09b6574c99d856b0dce08b411d84fb1d42251c9438d4f030a0684a3f8af1177a39ec63747df97de15b429946e797de1af49db86252d85179e14e8e2317dd0a7663285e7053a568411f87df18c617b45f784db0532259c7468c73225227341e883e88bcf0a6463289670bfe1b9c0228c6509f608ec3ef8c6302fa179c2f695a1049a381c3d883411d062d746d68e888dcf2fbc12184db17de1f7c63289670bfe1b9c6fd8bd892cf136c6c588a10a7656823efcc6509b62fbc45095d30fbe280414c896694031a44138933b0ad63614337894706e648224b3d5a1047e362c31385e31dee54ec74647df89b62284ad085fb0a76362a3b3c69105321acc93b90048cb34aac49d4531872242a217cd2191a0507a6300804483c714c417c81e3170605e40f442f9984e187c2988bbb140230042738675059a53bc54041e9940207a42738c0083d307a457642ab8cea3e020f4c53117761f7c8f541e394022a042988bbb058a3fec600876f03c60be461341e383c61d9c57641e383c62a042988bbb058a209c0be876f0eda309c3b18f63180255ac0f48cf9055603fc32c8c1f1d9a1b2a0f1c1e3150214c45dd82c51ff61dbc3b687d70ec63d8c3b38c272ace187c7b485828ecf062476541e395da14c45dd8a810472209c3b7874f0eda3d8c1628967049a1f8431081c703f201943b3856d2a1643ec31295ab258e4d0c0f1945b111e2cf23b3c53117762a04413876f0e9e1f840e386210ee61b943eb8c272ace192c2c18625164114c62988b8304b62f9c1508bbf19f914c65008be70ece14c459e856d0bb2307c4e890d718491f7e33a8c008ecf335460f8c270ce614c459e825514020b2407f8c0108721a1482f87650ece1da43ef87c1105615848b483c3238933566008c270a622cf44d58c251402187c27186850ce60b24ac8865f209d2f9e50090d7184a139457682cf0a622cf46008675008a1a143108cd5067e28042728675102e1f042b6965d17ce307a66aca81047618841678c272ace05f438a8561084932ae27485091ed92f9e27982e11e9e4282298d0d72a3605ec500853117ce309c2868b830592559c30f958719c12f9e4b3856d008a0a54a8d888f067e32aa298c4e509c230944d58c1e854f335453b897b09ca29a427a9067104a20a467688030fa22914298841f14a6346c53e928914fe0a9c79584b517cd346e27284f520ce20a43e88531083e294c41288031a3634de1538ac499ab29dc66a8a6899db29a453b8ced12f5346eb548a7e99db20a43e884f529d633562468a5e99a7028c8194c9f9d823ae422a8ebe98f30db4022825b04b21ce616f873918f2327a2dac25b1afd0af612d82bc845316d4114920c99831bc4a524197832e31ba0dec1bd19a531ee22a8c7a992b1afc7f38f6498f70dc4a4087890f6a128263cc39106fe3be2636cc7918f5235646a858c98d7114462cc4b90a29180e5de84b70c0530fe18c911c985704346794bcd9afa4282286cb6d04be531c2868295179a56ba286c69518560a6c2864c2b9856097ca63903116d930ae34a825f17a315cc3374bcf85a20a546154bcd96da07742b68045052a546c447886b19552f2e2568cec970f1b447af4b518d1a4eea587c62127f52ae68a881871aa60d72526c6251a8927666678bd89203551ca8542618486075c130887326c646e23fac2a504f209643fa94351089230634686068fe31a3469b459f8ada3964b2444a5aa0e419a17fc189055d07c60228b87149a07c429d8bce83e323040f882ff161d07c62528b51058a07c4312934310561ddc7fd8a4c894b167c8b984a48b3f07c417f82e9094a2404a2c822b0ae6096c7c842ff949a1fc42cf8bcd0c3e07c431285ed047e19243f487e70fae3d8c365865505fe160a3f8c59f13b112962528ab88c97188c2f693fa894b167c5e6862303e218940228a4d170e17b425293fa8b3f07c431289010c9629342cf8ab90f9e03245e847cf84b21a542b585fb053244ac0c3919f128e37f42c6464b8b3e1f3c61f8bd111822ae4526823b0d1a2c3c0f88625054a0b2c31086b30da22f2c342956d259214ac32544a5894a1fc261fc59f157207c43129551149a2a462fa8f228f9f167c55c862103e218942eb85fb149a2f44aa88e948b3f062470785fb055e2f42225d58f2a8e1f3a0f8c1f1008a2e1c5488ab90596293411c844b0ae60edc5e6862302fa0d2c0df444b949a01145c38b0f08962f420f8c045170e293434a81f117a2276415786790f9e05ec0c6908483e30114526890105322cac55c81f1049a0edc5e6817d1c0e167c0c543b7876e4c8a2cfc573003e4e7c0b4859e96573604589c8b500412bce0bd967e952315ccac7915b2a8e3eb4a60935d17a201145c385d720da)) (q (ReplayFast.packedGroup 6 0x82238d205290d0ffe03880af18ea0ffc0528e4487ff391c0088e3f2c0e586471c439580e2004471f80990845002e005838f99ba02cc1448e26800700bc3cd87970de2376c00180468513004471f863d0c8a391c72285b32c1d002e0088e3f1c860fcc038809900aa002c6918031025a3e3a005c0111c7e390c1f980990106020403d800b1b6e02dcb0d8c75005e0e547de8d871c6e31d40118e2700e20264a5286ef0df60a22027cc75004600bc71380111c7e0fcc0388099010234c421190a903c207943cb92b91c4a3ef48f98d87057238da005c055002238fc72183f3071e11441ca87791bb6002c02783c51c79013e0178c75009e3eb21cac071002238fc04c90a4871f390c0938055002238fc1f9807101323e3c0a18071002200bc63a804f11fa240c238855c80e3004471f80711c820e441c18377071e31d471c8e3b1c8a02e4b0382451c4d0e2642b8e3c80e3004471f80711c8a0e4c63a80b9028b1914713407180e2004404181450b6603bc500414580e2020c03d8e47028a38e489391031b620e22122c63d1c8d05160088e3f070e31d405c80c18c7a389a04fc38701de31d2038c01101de0542008c099018202d405d8e2719ba31d401181451c8e0044aad804721e637fc1ca9205296e01c4692927880e3051472380c11c4e02ec63a80b519ba0044879920500460264023836d2ab637fc03d8c810b66349c3058607064a31da008c1451c8e02ec63a80bf1b6e02d466e80c11c4e026403d86ed0dde1bc43bc86fb00220db43a683951c820ffc721809f00e238e41c68e450b66349c732830b1c7a0fe41e240718a320c64aac96070b8601c42348922813f31d401780231c7649e47e68381013e391471282450b162eec7fb43ff98ea008c59e8e3b24f20e04722855700d637fc0f081e50b160ffa59ec3951c820db4956846b1c7232041c68e44872b0e2c1ca837f1c723914b038e3a8e9b049c092874d1c86348c720838b06fe2cf471c40118dde1bec05d8c75016a337401180bf1b6e030471380990022048c71b82891b0d2cf6a878e3a8023051472380bb18ea02d466e80c11c4e1cdc0084857821a215c6c347378ffa052e0f286111c49004637786fb017631d405a8cdd0182389c71e80111c76052c1d0839728f638e489b8fe10aae07840f2857d1bfe0ffe7fb8e24829738f4008814b1c7500460088e410dda1e0c0a28e472a22555c22a85971c6e43fc721414b80221bcc39986ef0df6051472380bb18ea02fc6db80b519ba0304713807f07fe052c29093090a9e361c11e8107226e44fcaac8e3887ff4814b038b5d1c71052e72081451c8e02ec05f814b1c8236dc07b8a5108f608c62948e42829747dc64081f10b861adc528849514ad00461ff80111c7a052c5c140118182389c05a8cdd017e36dc05d8c75028a391c3a683ff073e038469186ef0e6e1bb43878023010601ec1908fad1a4e3f14228846928f60334008892321aa37fa0a5c0bf1b6e0514723874d0132030471380b519ba02ec63a86f30e661bb4017807f2c8a083471b8e250462052c08691ff1b0d08c60608e27017631d405a8cdd046608c45a9474d824e04947218e371a4611b43a643ff9c761bb438781451c8e0ffc1fb8fcd1c7a14fc578845108da348c0ca8d1d1b0d2bc63a68e3687ff1bb43c18e3707fe11443a68e430deb1ab423cc0e11a450ffe8849511167a38e20a2c0bb18ea02d466e80230132051437a9279008e1bd471d83ff0182389c10880bb18ea00bc05a8cdd00aa02fc6db80990dda11e438181231b0d1bd637a8e4115e22e0e721853f08d633d25aec23b226d2bc605f8db7024e02d466e80bb18ea100404c80c11c4e084437a8e41028a38e40178e570de2457472283b30eae49e45c1807b15e211a42378faf19520082578d63b2ade0c8c1348fb88eaf529463a46f5813202ec05a8cdd017e36dc0a28e3918ea008c1c596350dde1bec23c911f1b0d11e637786fb0182389c05d8c75016a337401180991c6e0a2603581e524023892122c5571bfd05160608e27042202ec63a802f016a33740118055017e36dc04c84791c760ffc5788e4106fe58d437686ef0dea1e0c38186fb0eae38dc0938123024a390c6c38d23051237fc86481eb028a4ae4122428980f60a24228847d08ea0d241858922851301fc03d80d91bea0a244788faf0996504a578c4791c760ffc0608e27042202ec63a802f016a3374011805501320ea45788b5d21261bec5c18df1004648142c583410f622eee0f0806a9707015463a8023257237c25aec0bf1b6e049c721853f19e92bc605f8db715e2049c0928e4308da348a578c4791c760ffc0608e270422189405d8c75016a33740118055013237c41d480bb18ea0304713807b240a4ae42c58c89095a182223cc0c11c4e084405d8c75016a33740118055017e36dc04c808300f60e5c18c95591f8a11e495684691c8610040938df112464ae223cd559072e03047138211017631d405a8cdd0046015405f8db715e244ec691847907f62cf61eb8e3c88f3049418c809900f637c495c847900412bc605d8c75017e36dc72084510182389c108802f016a337402a809900fe390c2948401024e40cca168aed821a12e4540c1071b0d280663a8e3f02a20e1c8938e3886e70dcc9ef49978ce6187c408496787e2029c211879b0f0e) (q (ReplayFast.packedGroup 6 0x315c0169640806b114400580111c7e38dc0278e4108d611b471d8d2301de31d466d8fbf0069013e71b804f0183122c00586670cda01ec06e8485063221cc43b901e809f38dc228800b002238fc63a80151b6e013c691828308f638ec66d87330182048c6c382b7203d030629780992c2a053a027c0111c7e00546db852f00e20264b15800d802a36dc0928451001601c40088e3f01325594406819504de00146c391d505d2003200ac451001601c4041807f0102213c66e94a50dda1c3c00a8d23006b0654b6e8d86802b002c141815528b1003629790552c69002e0088e3f009e33741448e3900160fbc15c400b809e337400a8e41006a31d40588db7002238fc29780710132002c84a96348017003422882891c72013c66e80b11b6e00d463a800b002238fc03d8005004a37fc0608e47048a38ec7008d2308fa11d40bf4245801a11441448e39009e33740588db7016600d463a800b00e2026423d96071a4651ec0928d0c8183013c66e80111c7e02cc060400d809e33740088e3f0166389c12280111c7e013c66e8015016202cc713800b0c8a391471b808300fe01eca27913521ce13a42af85ab0daa415c265800c8513013c66e80b31c4e002c144822e809f013c71c807b0106002c040831b1b6e218c713803518ea01c40088e3f294a1ff437681e50ef2389431e8e470c22586471e404f80f6020c0058081063636dc4318e27006a31d403887fd03c207ac0f28dff1c4a3fdc2c5804e863700d463a8023002a39040058071002238fc29796350dde1bdc37d879f00e2004471f809900fe01a403ac42307de0e2201ac0151c82002c03880111c7e026403f80af016e33746db852f006a38e403a810d1b0e215c140c1071c7a12e41f782811a6501d60578cdd002238fc01a8e39002a390405b8db70a5e01c404c92eb0dfe1c04399879f084601d46ef4035863638ec05c8e270016004471f808306320e741b183dd00690c6e0088e3f07e202dc6db80151c82002c0388dcf0f361e643c387910df60294004834903db116c06e8d22814b02bc66e80b71b6e026403f806915da0d3a00ac0ef014a33740088e3f002a38ec0058071010601fc040807b18ea0e546db854310c6389c02783a503da38e418d8e3d2416146c22884b9215907b60bd807b010602046db88631c4e004471f83f1009e175c011848b09de01c404c830d03da521c1ff86fd0f0e1dfc9e590bb066a18f434385a512b647c21ffc07b010602044318e2704761fba0f6c0230dde1bdc37d877d0f3e1fbc0348335084607b472643a59c4e37fc024908d0aad0c6e18d83af20750e5666e8c750046004471f83f100e2026447e83950dfa1e4c3cd84230a423c1425c834f813201fc0348f270711029600a8e3b001601c40088e3f015e02cc63a8e27045e38e41a78049014a39141d7806d1ca90d3e1a786ec872b11442368e011a450d3e3c1800b002a02bc1178e390166389c63a80111c7e38ec31e8e471c6e43fc2cb909905730f7c71e422f8166389c0578c75002238fc71d83f10132455c2cb863d1c8e43fc71b40158016004471f8083002a39141178cdd01660512117c0830016005472292ad08d6004471f822f1c4e02e463a89030c72391c7c580111c7e01940058071013216f415c8e3d07de108c2908cf4857313247cf8f04845f002c0088e3f010600d400ac46b074a3dbc7fc400b802238fc0418e43001614ac2938db71c8202f471380151c76013c1d2820d19020da44b18fb8841b0e9423784691889052e1d2832106c611a440d404f802238fc01ac6451c89005672180151c7a01fc0408083002238fc2958db7109e337405e8e27006a07947128611048900d603f80810106004471f852b1b6e213c66e80b718ea008c01780bd1c4e149c72083f300e202643f786fd0f0e1bc42389487009208d437084f727960d3c71c85970b160ebc3034015802238fc2958db7017a389c03f80810106213c66e80b718ea0fcc0388313002a1fbc37e86f90f0e1de4a8884f1078d005603883c50f261bc411d94868017004471f8e4307e601c40058e3b002a337401a8db7016e02f463a8e270046052c71e804f1a6208bc854414b816e31d405e8e270e9a004471f83f300e2026421187990df6052c3f7403580aa00d40088e3f07e601c404c820d1bb64292106c74d002238fc1f9807107fe31d405c8e27041a38dc71283950f361e643c387910c2238f4189951123be0f1c22f8d870972348c15c947c8e9b391c3a68e27017202f401a862b0ead240e3cd88fd80e233023abcc751b6e01540088e3f00e2376c37694a48e9b004431e8e3e802b002c71d8e43002a38f40588db70166389c01a80111c7e390c1f980710132108c6048799041a1e4471b8e2529c648046c3404998ea4ae40248dfe802b004471f83f300e2026400a8422871f0024b1a4015816236dc0578c75002238fc0388099000602cc713820d1c4a08443088e4680170e3c038800b0dfa1bc41448e2701721d5a005ce430016005471e832100f60ffc63a80b91c4e083471285571bfe05a401043ff802238fc1f980710132425403894a4802b004471f83f300e20e543cd87990de21e4437d80151c4e02cc05c875719b900560088e3f0422083471b8e2507fe33742ab8dff02d200543a68e38802b34cc25c84bb002a361a3a6c07b0632) (ReplayFast.packedGroup 6 0x36dc05180e11a4612dc228809f008e1bb4387880d002600d4052409f80e2012471c8001013e49e46288e3e814b18341008e4480e3390403880491c72029463a838b017a32dc0008045279a0574156825b01c62f7c4eb81491b6e451ca69415d80e23904b3d8bbc817b01240388e41045a30d402292b5279a47ac68a4071809238e40008071017a05d471f80510203145425c8c7529f61bb43bc8d331c7a1034a37948b0a3902f6038869b1c82012471c800108a2488c3698f991c7e0e0c0528c7529f61bcc3da84a10a5e36dc09a815c80e31a6c0008e43017a488c34786c50da600442288e431c82012471c8001004e0e2c0808db700e2149c71f8d51219e428a038ce411c8611440248e39004e0e2c0808db70942036c3d98d232daa1c3c03841018a52478cb1a40bd8d3639040248e39020202f46db410181ce036c63a8d230716115c0f840bd809238e42948c7b1c763eb471e830f07f202f463a80270716028c02388090dda12e43bc83c6817b012471c80dd1f0a348c71f8457070607c2024c00101e638ec02480bd1c8205fc7218455020105fe05e80491c8203cc71d832d045a13bc0ba8e3f06ee07c422d845908a6348c06d8db70a5e2f04375844c82eb101ca61946f027e340205ec0f31c7602f41f0804901c2348c0778c75096e05d4721845f03e20e0418b8e4482eb02f40008f98817b01240758db701c2348c0778c75096e03cc71d8e3f02a2380422f8e43017a0d0418e831f12aa579a05ece3b1c7e0fc405184b7017a162c6ff95630dda1bbc3bc86fb02ea38f41ef941519ba4f8c6c3417586260f1205ece450c8a18e47138e47113628ba024c04901de012422880f31c7631d405e8e3f095a05340b5c0eb1b6d053663a83e319ba0f5c71e800b070239141fb8313029a4aec1a8414d98ea026c01187850df61fbc03481e1021a39546268d86817b012422880f31c7602f46db8e0108f102f6075804988a203cc71d8e41014a31d40a68fbf02aa38fc0b58db7000202f4024416b87e20dfc6e7879b0f0e1bc41c7834882ab0f8c1eb8cdd001a38f20a6c6f306fe336ca528e3f07c63372080c1f106fe0042079c10101e640b2080d24b205903ce18c80c1910a210413640bd808a451a052c00100a101e666d816b1f7e36dc038c1952d32361a027c0db1b6d01266c380db032a348a00ace3b061e3eb471e401180a231d2006c37f001742cca52400787ea0fcc72388b11c85000600a8cdd015e31d401780b31c4e0004721800d1b6e049c0088e3f0a56001c1f9800b00e2026403f804f1c4a01240ff92b904fe1bb43798e370e66312c0a78d87046e3ef2027c02f024e14ac1f980792d961ccc378814f047e09fa024c00b010205d40ef82b51c6d00560008e43001a36dc09380111c7e14ac1f980710132108c3ce8733029a003400a8db6801b002c134807f0102020c4278cdd016e31d401180bd1c4e01c404c92b91bfe521c0f586ef0df601aa003c001001619b4b1f8da100150006005807100220264006804f1b6e05fc0008e39000e31d417686ed0de61c6c39980a51b0e01240a685211e0a12e40808e3701860552024c00d289e012466e804f0016000471c8007045e01c40088c7505da1bb43bc8e3f00f612e46998e3d06422212052c0011c7201c4008804f000e31d417686ed0ef238fc03f80a5020d01260008e3900e20044027800718ea0bb437687791b6e38fc03f810d10ae361c71e8107005312e46994007809e36dc005807f015e337400380011c72004471f80af19ba002c006804f1b6e05fc97586f90e3638dc6fa96dd289e348c0798d868003012463a800101de390200ac00b00fe001e08680c08003012463a80af19ba02e4713800b001a013c6db817f00e2004471f809900fe14bc014810d10ae361c71e8015020a0fbc69882a90576000400381c91c4900a60248c75001600340278db702fe004471f8ddf0e6a1e7c12280290632373c71d4245802238fc0278db7001600340bf8ddf0e5e1bec0248c75015e337404c806882ff049471b81559bea348a014c0af19ba002c333866d00f600a4a108dfe8093013c01f8155009203da0b5c45b1c0101260278db702aa348c092803f005e002c0088e3f01324ab471d83f1072a02cc71380490de25b2c712817502d6016c4578e3c82d7002c01f804f1b6e4ab471d83950166389c01781551a4604940088e3f07e2026402486f12d963894006866d00fe38dc38f8e47056a04146f74049807e002c0088e3f04d201220aac00b001a01fc12c80d8809f01ec041808110c6389c03f884f19ba02dc63a8071294a1bbc37d800b01021ff42ab81e103ca37fc712816b04b6077a01ac57d24250056005866b0cce19b404081e103ca00d2006c0111c7e114400a8e39009e31d4a7d86ed0f061c3c9e58e3b08d611ec7208d23001a38da091d699014b12e42668d331c79013e00a8e3908a2002c0088e3f00fe02e405780b7009e389c66e8db71c7611ec691863d1c8e029437e8713032a03068a28d86814b002c33380111c7e4bac89c810d03ca361c7128df31ae5013e00a8e39015e337401580111c7e11449e587850f221bec0524015802a38da01ac9171c4900560088e3f006a0fc471d847b1a464ab472083f51c8e581c722845100e202640608c75002a00346db87190e2614bc3b587310942)))) (q (q (ReplayFast.packedGroup 6 0x38eca8887891f7e06546c380e71b6e0494aff80cd04de001400a836d2a221e243da87850efa008c71c830f215a0cd425c80e3020e128409d8230806f122c9108d23004638e4001801506da000463a83bf004e101401286ed0e1e06546c380f7025e5a6489e91471166221c474965a804b31d402594a500e1008e001801507520eb41cb802318ea38ec7208d2308b60552011c00307ae005400183971c760eb463a83a91c820db471e8023026e0f8c66e800b08a21154a618e42804738f400a80030756036c6db83971c760eb463a83a91c820db46c383e319ba002c086845108aa225472195351abd000e71f80251c82008c2978db701b6348c71f80251c82000c72180371c7200541b681451c76116c0ae83b118ea01e466d84b91f7e06546c384cd02e9057669180251c82051400a8e3f004614bc1e08db6828b38fc01180251c8214bc6db841d0006390c208816b08a251ba011c0371c7238fc00a802301b6348c0ae83f107de38ec71e839b00c63914003814482bb000c7218023004a39040ae845108b638ec208946e82bb008c0018e43002a0db40b58e3b02ba04a46c3969925c612e40bad0ad1c7905ae0018e43026a00dc71c8e3f002a000418c839d082231d491080a7012e082c7998d87227a451c54c802082bb00947208e3f002a0db47e180130dda057473f8c7482bb039c011c0371c7200947208e3f002a0db46db80ab00460e741d880dd1c763914691845b07e255c4092820b00261cb462b864505d201d63f18e2680271e0c387834900260332011ce3f1b6e02ac0018e43006e38e4012801506da31d405e8cdd294a008c07b86f7027e1e7c03a4123ac6e38f205ec0ab07be38f41f784230f361e6437887912c6a013600483c4804702ac0119118800738fc1f980251c82149c01b8e39002a000c6db80db1a46048c024845706da02f40268e3b07363912091c457025a1c3c3e296e10a0e361c03bc4b92d31013605385270dda1ecc03b804c817b029c0968fc30d5a3eaa001ce3f004a00dc71c80150006390469184570286149c277836d01ee0e741d88e3b090e39143568a670f6601de2fa84a0800738fc05583f3004a3904293801506da037463a8423024e02ac3cd879d00061bc439994a5009a558c2a78cdd046637fc0378e26806f00947208e3f002a0db401b8e430a4e0fcc03b8db7017a348c06e8c75020358f4a7d40bd824e02ac1f9852708ae02f428384b90202361cb1596e08203041c09c8e36817b02ac3e4879d084501de71f80371c860fcc0128e410a4e036c691845700ee04b46c396990972141c07387c718ea1bc4a7d4077806e390c0128e411c7e036c69196e11f7e1bcca7d804981ce31d201bc0371b6e039c01280371b6e036c6918e3f18ea53ec376870f0ef2048c6c3819508a2040201bc32d004a005401b8d23027e03741dd841108f6147201bce3f004a390429780ab002a0db401b8d8702764b8c14040379c7e005401b8c75004a3904297836d009211440ca80350e3238ec3b583a706b6128454a8e448093012471f80251c8214bc9848cdd0156005401b8c7506da01dc3cd842307ea391c6ac8e3680ef38fc0128e410f0e544c71d8411226a38da024ce3f002a00dc63a80c5004a390429780ab06da0004398872f0e6a1e1c38986fb0f3e544c2118e3b07ea0fbc1d38e471c7a391403183210c8a2134713828b29f204ec81a87dd1b0e07840ca913908a23374b0f806f1f1100de0628025028600a601f80f6804b38fc00a836d095603ac07780e11b6e31d469180251c760e6471c94fb0dda1de40248e43005200dc6c34049a9f61bdc3cf852b07e62062014c411282a04ec71e80290a2d00dea7d86ed244238ec092802f0156000402b80371bb61c0c72183f5017900dea7d86f70f3e000410580771c6e3a742958e43082218fa012c0eb1b6e0384691812501de31d40178e3f01560054255836d07e2380422f8e43006e0ebc91080491b0e015c04f86fd02ba389c012912319b90576000871f017b391c4268e36804b03bc63a802f01d636dc0708d23024a38fc05580150956380422f8e43006e0ebc0248d8700ae0fc41b6809f0e0e082c0618e45065a117423084b5091630d405e827f0dda1e0c387903900de37fc01282b9045a0c4caab887b0b32095c92786dd2a62298a05ed3c90361027e722834318ea1e1c37894a5008e013466e800928f606c43fb83d3043e4f22024ce4518ea00541b69415027638f402486f1294a0134038ccdd28f601bc0d84049a44200040cc820b012e105431c8e46806f038469180eb1b6e38fc0778c751c02117c72183f1015600542558c351c72009ca7d830d22ae1bb4377870f006e361c263941507c900de700845d08c200bc02b80c32072005c12b85690cc100d6b6893ca802b01c40b5807101de027c03880e11a4600d425681f1009238e42288037061a005201bc07108a203bc63a80491c72009c05180470dde1df43768779091608b4199843708921e843d680371c763eb471e80bd1b0e3e8c0ae880907f220c20aece3b08a2122c7219407204e452c33b85bd1f72173a05ec7790e1e40e48ef868b280d00de03880ef18ea012471c80270146011c3768779006a1ab472195e7097213ac79392431c7a50541e68d870042015c061815f006d00d60248e3900e203bc63a802701d6) (ReplayFast.packedGroup 6 0x3da01ac05f018a00c40118e3b001a38e40348001082204ec9718107012e38f425c820b00b600d46db80f7024a01441d18e3f07de02aca0e4035801a38e400185210a8e039c71f8c4f18e90096013963480470d0c0068069000600040118cdd207a009469180dd122224bca2a80a4804b000c27680691c82003471c83710686116c01281f1085638fc1f283bb006a361c07392e3229100960348e4108b603141a1800d1c72000c24385090a1e041c29e8d87006a38fa011c0691c82003471c83710686000c29080251c7e10ac0118d2308b607c424385090a1e151c0838db7007e361a011c003001a0194276802307d500feaf59308804701a4720800d1c720dc406e8c75294a1bb43c194811c864b8c011402580d239040068e3906e2000c29083f10142013c2118c750f3603743c395131a45003600184ed00d239040018521000200fc71d80471c7e0f8c66e804d1c7a012c0128c75294a0034379845108aa116c3998e431a46101c2a3813f1b6e357c9848d8700be04146748e36804b012c01f8e3b009a38f41fb80471c7e0f8c66e80691c82000c29083ad01ba039c6918db708b6027401281f1021a44fc243850f1501012e01f8e3b008e38fc0348e4106fe012a026c04707ae38fa023c03f1c7601a472083f106ee01343cd87970de2011c71e83df19ba529463a80dd01ce348c6db845b024a004a026c03f1c7601a4720837707e2000c290806b009a31d2035c03f1c7601a4720837707e21064001852101ba039c6918d8f1b6e116cab881250156082c009872d18ae08dc03a404d814e108a023c0691c820ddc00185210f0e1bc4a88845b03da348c63a80db294a36dc05e8cdc807f00fc0358c74807f00fc71f839701e500fe01f8cdd000f01a47208391294a1bdc3cf86f30e66026c001852108460fcc1fa83ef1c86391c71e92e300c61cdc6c38e272612001c6db403f80d239041f183df1c7e38f41f7806b18ea029c1c8803f0f361e643788791009a011a035c0012c1900fe1f18e3f00d239040018521014e0e4401f4069800601a42a58e3e80d3000c27680ef18ea01a471c804f07e61504721406980d20e640794069800603bc63a85211c7601a40358e3f02a20fc4053804f1c72259c21185970f361bc404f95631bfe13b42c591cd0c1101ae0348e3b000603bc2a8853f1b6e390c0358e3901c212cc691845f029901ae00185511b6e14fc72180ef18ea028c71d8375004e011c37a86ec80d312c4001404f80061484080404b9f0e31d201fc3df0245009609296a708b6004c39640239b0e000c290838b294a1bcc3999309009d005688296a68017529404d90f48007002c00183db0006002c0118e39002a0db466e802518ea0ed41d18e451c76039c6db809d007e37fc2bf830d19ba00ac19a877b0efe1e0c37e919100d6391c30881e6807f009463a80e71b6e005400183a31c7603bc72080dd1a46116c1da8e450016018c011803f009634e403485ed0bc6304499d8c1280d32b147d386b70cc6163403485e3181605244f54069974a17745d1404b92ea29645338fa7029228fa01fd41f25861634479956723b620d447d40378e5a08cc0a7402599ba000c0118e39002a0db401b85d7074238ec1868025007e05ec00a836d294a1bbc37d809b004638e4015822d186a1ff4034921303c20b3c2be86231fee38940f281c10e8a1fe201fc09b1bfe1ff40be9212804b0054001803706da3374a5286ef0df6002c2018001004a008c71c801500060e8471d830d06da5294376878307663904a408e43002a0db4a5286ef0df61bb404d802f004638e401580550016000c20c822d186a1ff4034921303c20b3c2be862303164b8c0af8fd11b0e1b6408680fd1fde28ca01bc01506da337401f800b00c6008c000803728f606c446a87fd03c2062c127816d297d00de66e80030016100c011801506da00dc025857d0ffa07847fb818b1c4a05b40f28e270002539a025c36d294a1bbc3be809b1c7200ac031836d24260cdc185830d108238ec53b839f1c82123424d8a69283e29fa01bc36d19ba529437786fb000200966ff87fd0aae07840f38e270fba21a2005c00b004a03847204025804638e400580dd18ea009c00a836d006e009400580231c7238f418786ed0ef2012c09f81371c86477c6c3404b8dde1df40258cdd006e3914910800100160374011848b002a0efc71c8c75004e38f4187836d00e2347c6ff407181ba40f4037884504d251ec1aa913114b21a4406c404b806e3914910800b01ba008c2458015077e31d471c8e3d061e000c1b68de9294a026c37687fd24261de40f0857d0afe37fc06d8ff71b6e389408681e52c2e361c7138e47026e087c40740379c7a005400183a11c760fdc0118e390016037463a8027061e0db406d8db72c6a1bb43c1877929024aa41e38c6b1c85002e71e80231c72000c00a836d1a46002c1d983a1076a390471d8c7508b6009ca8887890f1a3efc37b81952c6a42b46c380771b6d002e6918e3d001600dc720400b804638e4001801506da03bc1cf8c751c760fdc025800b00e2567a025c003002a0e7c71d83f701de31d472280231c72114422f8e43080e012ca378db6809738ec051915715e20f4a01bcd2300060054245803708a2115c22d8e431c76101c1d1946f01ed00de6918e3d006e00541b680030746)) (q (ReplayFast.packedGroup 6 0x20043eb909b004608b4a19899916d5013e0d4810d16fe00b48368803009e2a7c33889b3045a38d20d4c10d16fe0abc0c3804b119a06a45be85fd10d644720d4c10d16fe28cc57b82af030e002c5a38597032606a40d8c2a1000104360058b470cbe2df41518a33181a2bdc024ceeb0145002e174800b00922dec0868b7f036228ca086c04916f6002c0714049809e2a7c3108a3304720ba4557822d0091013e02582ff03122dfc300943e80930aac011400b85d2013c5bf802d00162dec17f8a9f155e1884024400b93660b34519804f16fe00b4836967f02f60964025836d119a002c54f88450af24fe4011822d28662daa005c8010472002c9c7404f80960a64027827902f62b145bd952116f9013e519804b053208fc17488cd1cee05ac30087cf049a2df42f18e8c8097012c5bf8b550be608b40e48045055e062454f8aaf2161012e0f28a9f0c4228cc11d810d009e008c33a822d03920114557804b1c95079e2fd8e0e83cb07241528dbc821b2d542fb8a32809f05ec0f28b7f054a013c93381c8809f01145a38a33047e07244d981e516fe013caa481e916fa079c5aa85871b5204347428347095a2daa086c0452dd240d4a5f89cd0fc6590c082810c83d32df45a38a330c4e08fc778953b1d11013e0118b55091e2dacb3f804e83cf59240e441e5855e07265bd81c916fe26cc0228b47059a2d54011822d292e16020e4ca33008a2dec0f281b1836207220f2cb5516f6008c1168045168e23344d982cd03be2dac247858083bf0a643fa81d98c0e2f2a027ca33008a013c5bd80e316fe0a945e581b10c0d013e0228b4714662d540278b7f05fe17e4a4b8a9f155e3d12027cb471466013c29d8b7c8363013c5bd8b4703620762027c5fb1c1e2a7c557824d0c422d1c11c82df187a013a0eccb47047e187c339804e839317b457b8b7d0326158c3d541b1859a26ca0ccc2a51f49065631385df276d04060808a9282ff218435e870882eb08fcac4416b8c02577a0aec50d01c50556a5f89cc82a3369c6158dd6829f0df4798414d8ade164a086c5e51892043467541458a16135209bce29191d04be0ec852c825b0f4ca8b412981da3eda091cd0f14a904066dd8b3a81fb15cc1a540f385262cc2069cc612a110336339881718aa1ea492840bd899e041a055c32d1cf1029621c8d188147064c00040a18d224faa04fc02d20da202c3bb86bf1fce351204ed6390b4240943c5409ba57a0af2034d24311ed017e8958183201a0964348805f096a2b14a6887db1a0e037406995d911e20eec034921703fe0a34ad7820480d301a4710822b081101a6895818304b20a34a418e2080bf1a4480680690d6e181caec87f500bd01a612c869101c20a3c89587db095a575402fd12b030623fc12c8691201a440479b893100be2cacb3082290ba9017e80b86c50c3601360ff83ea8047013402f8c0d172e008c564805f009a0a648068bf700d2297203cc61f29e601de3b78ffa80d71894963405f963a01ac950805f009a0a8c03aceeb000101c60f48cd680d7013432f805f963a01340118ac900d62fdc0c4954900bd01ae52e8b9700d3187c339822d1bd6277202fca5d17f2178c9508c8a809b017c5fb8bfb009a038a02fcbfb00460bfc564404d97f629340118ac912362762023c02d0091008e116804d172e1884011850d16c20b1c0238023009a30345cb402380be008c0348bfb0bea2972034ca5d009a2e5c2f1865f17f1008e310822d00461fe40268b97008a2c74338867317f62fdc32f8eb10c024a8461b402394ba01345cb8b1d100655e45fd865f05464a84775802280bf0b3c4ee404d8c42297411c804d17f619c4165804f845a3e02026c22d054a00d2025c0391ee501261169076808f3f545fd403f853e00d611e82e903c20934014cc3b23d500961658239258d008e1518000802311d406c400b8c462004403880b0fae1d3c3a38777201207e40e29083004e044c005400d805e0e2c051871d0049001e671851480070c842058fad1f8a4b8cb6a810680030004034800d1c72008c71d80111a46000c71f80dd18ea001c0278cdd07e60fbc02e903d1c8638f406d847b06422f646af400380060044691800d1c7201a472080dd18ea0e2c012803f1b6d000e0118e3b080a0044691800d1c7201a472080030a421bcc3da8029006a0d8c7e2845108ee037463a838b0942011c7229221005a248c071911d0362294a023c0111a46000c0118e3b06c611dc92c882104d20abc052403580521bbc3be80231c760c2c1928323006a39140068e390022348c001806901ba31d40138e4107160cd42be8f95014a199c5c34035800601a4006801d0bae3f3c46a80a4805310ac0014011801a38e40348e41000200a41b6838b002100a606280351b0e04a4023802918ea36dc0118e3b001a38e403480030a42000402883a3074e38fc72280ab00923374015810d220d01269108051074e3f3c1d1903d122213b41f295670642364c5e4402980d200a2023c003008e390c2a48f70808f00d46c380691c825b847df86f3009200fe0068e39000653ec2a68e3e806b00c40068e39006a390c096803f01ce31d40238e3f07e6013a023c0e718ea000c0ac812f004638ec00084050aa6094c10590a319ba529404d86ed240e0f6471e403f806a01a406280231c76000c000855d2a7a) (q (ReplayFast.packedGroup 6 0x15747cd8f9c86e700fc30f89bb167e368c5c4435198223f9460e434f8daa05642ad803b043a39d21a4c23f13890d1e61d8f808677022447f901886170c2c5104337807a08eca014335ab5e47d204ec217013908860c4826c83db197c2fd8e9883bf4f94508417f8ce6384a0a3cd7501be3bba003c007066e13d40a3817f0442077c0f6833b10463fd41a38bb7066a2ce20f6c1ed0a6508860ef814702fe17fc346910b0ae60cdc16484e5055208841e887592d86597c7bc899d0c4a071c2e88399072e4e1c358841b10461b4c032874f0636217455883d503e908860a3817f0bfe1a341558573066e0b2427284f508a2148428a834901fe51c48f287bd0f861ee431287af0ed2333c30b93150b96071c11083430562118c329848b10221ac431a86370c661b4c75991291e910d262ff9535069234dc5d5434985921394339861f1dbe34dc581417f828e0b2427282a909ea1a0c228817f069215cc88582ab0d1a0d3c339861f2142189466786170c2a4c541b186130e1a2cac225434f866e139401f841f09263e5a1a4c33b28450d1e16484e50ce6187c6d1926117e50cee0038337059213943dd831b28e2306a0bfc147066e0aa4228852102fe14cc3348efa82ff0f44275857305561a344aa866d19a210cc8678d6e828f001c164828303c60cdc27284f50d06051c8db82c9050613943dd831b28e230720a3d10b2d861d643128d411799001e19b82c90506139422885970c4e4fcc514817f104600fc3dd9471028e2ffc1548bf10a4213ac1e885330cd2198c25a91b12a72001c7f48cf5228e10548038de117310cde19b91cb066e4cec19f82c90506114429081e30c4e4fcc41187bb028e262c70e433785920a0c27282a909ea1484833882310521f4419b94eb1f2e107c0228233054a36f45c28aa70c4255aa19bd06710561ddc2468493295e01145c24335896a400a141c4e509ea0a0c2e9417f892605fa199c6bb11822e1a18fc17d0be21dbc3b887d70e8a52b4804431b8ce6425a189cfa9055d0c3e016869e82e7062413c405f8532017a0a5ca3d062a09345c288df1caa05cc20c841f004613b434b83ed07ca320c73083cb029505ce5548621147a0c541268b850bee15b40b985fb173636e41878e2d03262c0414c8e86861f15b45548621147a0c545c285f702e617ec5cd8e55049a237c7cd8697125e008c32787e71ec60c4c18783471726223c6d58b01274e2e52189c56d123e333465d430f990a454c3578c7e82e705cc5ce417f883e1a0c27a817e8617286c0a4896a8607291c0a4897c804b1a1401242f38cfe2a42176d6a506e50b462768aee857b17a461742bb8ad63cfa104c2cb04110ae62208416856f137c896414589d2051215ac4df29b50ab614d8534802304fc00842ab8c5a595a14fc66d145501ce2ba8072851315c42d8415b8daa056a141c49518590a06362879484ff13a442f425f86da0c0a104c62122f907b62b9820883d31b4492c86bb09663d8487785591f36357a025c4ad1d7d00f60f48a1d007a09e402541e99496011451d897103da29440a484e50cea5bec0228a3b04de25c40f68a5102920b34025901b0c3e07a401f41ed809612cc368803d054a193201ec03d03da095e30f803e83db06243108a08807b25c401e85d703da095c52541ed808a28ec025814903da294212bc045147625c427386752df507b615286ba807b011451d8971009600f40a48a511ec20a9450e86bb170e199433386630d1a3e5452a818903da282201ec04512e205ec01e8189007e19cc0228a3b059a012c9b7902314a2136c8e6403d947625c41668a09007a0bcc31286270ede29543a7857306961f82127d4c12369012e0228a5712e2093c12b906d100e1b944018a09147619c402593e90c4238d40ca862509c22954b618a4e84af093c5048a3b14ae19c4438802d01c600fc6888813021a0ef48f5425385fe00fa127ca3b12e20b3452b82ff007e295c2be82010c3e41dc52584e712e107a6aa48a1d0d0a07a402281891476012ca5d8a0883d31a342b585fb10e218942e6816703d109163b18f5484672f7c5ad89d71722077e0a484a4823300b4836403f84ae00fc58a811917b6077c65989d283bf077c12d803f068a2f8c529853b17c21a3408c8bdb09ea36440f8843d17a1046601f8345125e2f8a01fc2331ec208cc0ef825f17b608b4122803f14a62afc4e982cd25e21dbc391811901f246e2119c1df04662f8a0efcb57058a094c0ef8be3005a13ec04f87f320ee14945ed824f13a5077e497825316ae24245ed8245094a077c0f8425396ae0ab458a89d304a62f842b988ed17aa27444978bda849f0b14129824f17c1094e29d8a52849f15cc1278f6117c5093e01690af20ee189427092d917a909165ed814913a508ce12f8679005a093c129823320e6091412bc0451719094e01686790d3e1ffc7b1867105a242bc0c08b8d0c4a2f848f59509157d093e4e984e71785091612f82cb22ee2afa119d1772aa508c607f800a845f1944963421fabc6008a0f6c6890c4e2ada0f4c5fb076e54a401040398d3e2004403874f0dca1f8401c93e883cb0cec93441c98146078a0d4c42b0ab90436b618697122a411a045d65b1ee1013ea5c82cb25161dba025c08b1475002e02588cd1466002c5a3810d16fe013c5bd80e30bde0a54a8d906d02f6) (ReplayFast.packedGroup 6 0x1d3c027805300ae016c08e82ff2a3605ec0f9850d1a260c4c44b84c507a222620f9c05500b2188408dc11b03ee0b3c41d411d8e9e015402c951b110205ec794951b04b2014c44f8183023a24cc49a8579004104763dd87a300ae016c26289431356253c50c891c8237015402c8f248147013c02a805902360474446862110da08ec08c88010e9e07cc0bd817d01450476027811b005a212408e88c305920bfc47786790c3e0ed4839411d8236013c6a286250c4e0ec208dc04f0236223417f80e311dd046e02788ad0cfe21b492088010e9e015402c8621047607d41678848822b0abc02740a3855e23ba027c11501460ea4456804f0236223416783b700ae0164152886d023a1c9c390875120a6529c4618fb702f62aea08ec04f0146046c08a888d059e015c02a811d076b139c46e43a9809e028c08d8115111a0b3c1db805700aa3d8447584e5023a1c843dc87250f4a028c08a83b71ec223ac02b805b2336239c0518115076e3d84475805304b223740478a19250e238a08ac11b07520edc152804f00ae04540a18149113a49640f4889709b613a4a148898822b013c166805700aa54bc3b7872302290ea602782cd00aa016411e93af0411013e05188491076046c41f823900aa0164310804e82370ed408d83c1077e008c4a084e1014623ac166805700b601541d4916887830ed442c83bf925e0eda1dac11b00ae016c1df885323360ed43e188430ed20f0408d83b702e60a647eb43bf8236028c1df82c9059a230c1e2c25b1ca50efe272811b0146015c02d8055077e239c8cd83a987521f0a08dc0a3078a046c42484eb04860f4446180071bc6238a08dc05700b20f141e5811b0e42414c67c8f630e56139416683b700a60f4c121885b119e22ac2b687df0bb10f4e33993028797090c42383c1058a1d8c3b78ffb10750f161db80a3078a234447543c584860edc1e288d100150f1602b805919f21d8c3b782c5076e23447fd887c8783028c02b8059108e33e442443bf8292400408d43b790ca0edc2738924876f028c47c8865059a015c02a8059076e229c10487530e5204721dbc3bf014623e443282cd0486234c1db876300ee22221dfc865014623e402b805512921384166811d00ae016c39087b922d224921dbc0a311f2015c02c8cf8876b015c02d919b20d24e9a1d6c05500b20822051d0d7076a016c02b83ad01460ecc4a4892522d21f0441487bd0f4a014c1508ff5117e34ac50c893c876b0eb405183b309e62522051c9570546197c6068eeb10fa045c05188b6875b0eb41d9cb7302210eb6432895700a6016c02c8889075a229c1d9895f0bda0f443ac81170c0a14cc3138e7d0c1e3d021d9c04503123c2c76543b1aa12045a1d6c621059e139402b8055124a19d436183a98e560472097c0e10fb501361d481e3075a04bc3b386c50d22096413c81832226008494c88f1009a09e40c1911326ce3d8412c869105323ed4148802111e20a3409e94d11a5904be1d683a903c609e40c58ff7025e05b479743ad8752078c13c869105321434889825902e6061c689824d1f6a0a44146813d01ba038479e88f11a0e465472e82fb0a2a2a8c19b8e8a875304641d683a9076208f49f743b190161ddc28683ad138e0bac1d443ad84860eae12c8e528753143429c8ba50752078c49783ad17650ea628683a92cfe06245db817b0a722e94341802d02321ffc7b1861f1ffe3dda1d4c50d07522ecc1d58f6103c50eae5598a47075600b434d8605049a08ec1d7c2971d190eae08c88010e9e2acc52382af02f60324312950b038e271c55d43a99566096429083a903c60e745db82af030e3ed49a7967b17490ea688982790752344c1d543ad90a22e6a1d4c2790d2243a41d4843d07572c245cd43a984f23fdc78d43a5858a3d5c4828ffb0fc90e8e12d8444873b0e8c07181e10afa546c0bd8ff716da00b41d2822d073a188c33c811920ee3ddc40082c70cb61e8c68b844913590e960f0857d01c60e8c12c951b052a431480743a38d36038c1ce81e107460b2c36b89c3124246647f689c0874700b4116862320ed0e760718623059e011a0d6c8cb18da06b40d78c6f190e3d321b7c06306dd0e6ea3d8eab00790e66524897f1e5a29ea0abc5630bba055a1cbc39b21f10e567d690f107cd04461518110871f10f408343858b1644021bec27328ae0e12088c37d071e1c140bd81110da6548435c80450c021b7c8018eeb24460e540518a68872b0e3c382817b02221b4ca9086b9008a180436f90031dd60e5442880a314bd0cae19c832a872b028c53b438f8e0a05ec08886d32a421ae402286012446400c593837d1666214458f4389891e49721b8c3711e623c841ba8cc686e30dc4789837f195d0dc61b8838b197104461be838902221b4c35a86630cca1b7c35c80450c02008c4f0800713523f5c5b2438982221b4c36f922317d5044636986b90d6a198c33286df2446400c0888b29008a180486b8c0b13523f5c60289eb13a22dba088c6d30dbe1ae4022860110a204441c1d0d718410df6369804520061b7c91092230076156c1a7837d21fe20bc57d41118c3e1b4c36f86b90bae0114300870502f61ad442884370cea488c86b81110b0a0cb44c58fd71546305c4fc87170015044611686750cc619943e587fb13523f5c088437d82b21b4c35c92232006))))) (q (q (q (ReplayFast.packedGroup 6 0x93419b8e8c806f003c01e8069025a059c04480cf096600dc91085ed007e008419e8270825b0a5c12c8f7e819f0a5c04481a302ce01a40078259008a038414795d504fa0574b29893503e204b499280cf222904b600783bd007a01143d3911d007e350403c8372811301a414b812e80d301a434a8663052e003c01e804501de0384a3d828b043a12241264069801e1a543488297050e204c7614037801e096434882990d6e1acc3628bcb01c21f6c14881a100d2579c364400f852e04b40448037001e0bec783912b04b2011407081a70262051caea82dd040a12dc34882910fb6059c49888f711764314b2d87f0840b0964b3d94d102ce32fa0d3c081012a10ca0a3c0e1008a04c486782e282630a2c4ac920c825b022401b800f05f6152c783400fa256022401b82592696003c09680dd01de4dfc30580ca825b096434890ca811304b414b8089018a00dc12c80dd01c2440434886950c1237dc0a3412d811203740448297018a00dc12c81a702623f1c348967f01c20c2409681479db632741bf8146834f096434a8fc702633484b3f40c1a626069a044c03704b2011414b81310d221a5406082052baa0a1c876875f00a209b41848d6b07c621bc7c68089106e02442bb4205852e04c434a869104b209b418482971d8604b601685e0818304c434a829704b203040968fb5051504b609886910d2a0a5c7db8309009a00dc143812d040a583c028420585b60a5c01b84091ad5030600f80c082630a5c12c80450e820a44aea81312ca63eda098c741052e096414880452baa44047e382bb10820084337829f033d00de02280370632397c09882050e8257540104205826200dc18c8e5f04b2035c79b4131806e04c410283191cbe0964022829701ae5944a2b875f1a8504c618c8131040a0c6472f80450ebe1d02102c3190183438c14b80c1068104c61b28363034259ea01bc037064a0c8c00e801f04b20a5c898893511c20da4ab7808300a20a8c7554037852e00da044c045040900de72f8259008a0224878912f006e57540989677124611dc0108167052104c61598e5f225e43c401b80452baa101467482590b82068c2e490a72c0604c468042b39cbe44bc8788037008a575412c937f08ee248c13640899cbe0224028808306ca0d8c01b83612ced00de12c91bd006e0a32044ceab05660b9c303836706ca0224179cd1304f10b9e7558e5f04b201147dc85bb28ee4dfcaea84770b8a0894041903d07290ace7558259008a182c306919f0b760884a3b824d2baa5a3c2f38f1485471a442db860a84fb15d40104171a52605c211bd58f03c507de0fb8044844b2114727420d887e0d54993420999ca44d20fbc4b1069d07d64ff8c2313a22e020f5c2df28b2026a0eac3cf01a1070e7db833522e105760b3894682a31aec7cd84b324b2039c0288f5b03d1034e63080d32a46563a08dc4f309fa2c9208bc25b1f6e39a40b48cbe822b306c8088c1481734ff49f88aac814712d40884031830606840ea92aa80570a94199401383260a9403a40098546197c03a400584fa5872001d29119e6014403d807f0106026405d80b9016e3ba4746801301de037400181e103d649ac70c81691fee30fc0104003809e375c6a4812500623bbc2978cf3000a0544083800309723b8c1f780090e5e424c11b8c5680131e4437d83c700125722002c12518a65a9c002802b0e623b44389960b2ca100de23b85c880273b6c02880bb1dd20fc405b8dd701723a3404c80ef1dde14bc1bb803d01ba352422d9571024a004c01b406d984229dc0c98b3280b319cc30f817480af10141068e5a80ab08ec7e98e4a80a7096c8bb81d704065a2c7db82f5043a01b4128402f806600bc0e1404f809e014c400815c80a7013c3b1805505fe016402b805301c5016602c805380a6046a02cc04f00aa0bfc05182e904b6014c73180e3022d015e051805700b207da029c04f0146014c3ff8f6300aa1d8c02b80590cf233e446281d703e9014e02a811500a5016e03e802080a7016c02b87bb22d21d8c051804f00b2014c4a18cf901c60eac463405380a607be12183d10c8e19a46e8411580aa0bfc02740558f76014c02b805b041204540bd805522d207bc44c84eb021a3c220f7c74f075a028a02ac74f0146015402c8893059607bc11c887484131d3c0518055044a0824449927d10e90826112874f0146015402c820901463a7c41f42258e9e028c02a80590412227a0fbccf9119d045e08b96b71101028e02780a302bb057418792410d421a7c2ef8117009e175c071805311022ae443c849110e9057633c804e823b21ac173411b8232013a051c0a3023a200408d804f01c61d8c0ae88b9044a07dc46741f58d9606040fa422580ae016415941f78ffe3d8c0eb804f0cfe220436586e303eb1894ac7811682bb013c17f811b809e038c08d889f055e20043dd805700b6057444c9169112505763ff8f630ada013c75484eb2cbe189411291f327ba176a08dc8010e9e015402c862102ba05ec08d415d809e038c40182af1172220417986250c4e435c08b894f2d864e544a1411d814620043eb811d0c3e0574027802d00a6015c02d829504b2546c0c1817b1696160c08b85610d2a19bc0f989511b3d07ceb76802082bb15f4027805700aa01640ae82952a363fdc66f8d8920b2041208ec8010f76) (ReplayFast.packedGroup 6 0x187c130803e82c70cbc24c8b6882b7098c49640a1893a02820a5c4e10f1d04a62aa815a8007000c6b540c78eda3d8c09480c710b6329a094c7730dca003c11e8b190bee3d6418f8b3b018e0a4c65340c7a2a208f431082cb05d20784007824d11b6031c5318f81187a30cc61882df035e04a461440c7a2a2175cb24832d0c420b2c2b686750fda1fe431287a525b2031c15a8a74818f188433a9448813b51fc0c48f510b1d00660de8065013a0062032c0c7181e019449c818905fe3a6c0f18147854a0882096ce491e39031e53580c7174a051c0968ffa828f29ac0638ba50bda1dc43bb880320da078c08f83d3025b0b344f5411f89b647341164065818e2e9456b82cb023a303c311823d14d617b40be811f0ede1dcc3eb874f29e61b942c281f909b6193c1968065262d04760638ba515ae0b2c11e8621023a09340638ba5054a30ec5f589eb09ce3e0208ec11d03c5047e53580c729722e9208ec2af02f619e453580c7174a17d401c40c78766031c86b8c0a818f031c60781e30a4219c45f5822d09360bfc56b918d100604740268b6f058e38c208ec1e317d6126c8c680c7181e0abc0c3804512721a642b680a5180a251c08e8884818f078c2908beb045a126c071811910021e8c01680450d46113c4cd8c04813b166c4f74061825a017c5ce81190ffe3d8c00b811f17361a5446f82590ae619bc0188cbf128e2e4c5ca93b90c4a2c4a02fc01700be04b200bc017028e2e64554811f173604b451e824d280a17b414c800f0bfe3a3200bc14717322aa4310811f173604b413788d9173a04640168801100e1ffc3eb87470dca1eb40078a3d280a0db4587817d2012193c33c862b0c5218947bb9087038a158432d85650ace06340538027013a0674a2f873d0e7e2e4c00b80610a0a031c2334147825a047c0678b9a823f189c0a38b99025a047c5ce8173155228f42f18b0f1d6a1f9a08fc12d0232201c372802d023e2aa45878a3c823f047c0a3c6810c4e47f44958a3c8263189c6a2412d825a2e6c0988b9d1602004c51e4131828e1a6c17f8130828f04b45cd8aa90c4250140ca412d828e2e7409680e3173104b60a38b9d05fe051c5ce8b010cfe04b45c285f30d3e201c372857315520abc0a58a3d280a05ec58790870c4a06341274147947a04b45c2892f0046107c1168147173217ac30f817f02c60c544908f3882c7051c5cc892f00462c04342812d170a107c2f5861f0332051c5cc892f00462c04342812d170a107c2f5861f172a13cc7ee86252b1e07440b14199903a5b0a0b1c9bd1732187c0bf8b01172a169c5a0825b0f01057636882a50fe1051e2fd868d025a237c88e812f05da2ae469f412f8ad624042e6412d825e04b45ce412f947a04bc15781471736189c06481891551051e99d812f973204b40974131973204be0718b9c825b12d40968b9b0bfe0662096cb010dc628f208fc2ff1731033e99d800e818313f463440a1893e008a027c29b1a550036027800c8113013c669406f809e32f2034c04f2081005e027801680c3013c3834037882a44d200ecea5131252e4651400f852e0964136803700d2182c01b806f0452059c00e800f04b21a542d7866f128e110c01b806f0452096434a8069253200dc8da860c803b018400e958f0181003e0378069006e0964022800f201a44ac30481830b5e24d4aea9682801f01bc007825901125a0c8958167197e4052044c03d008a575446b8891049608e4740406facf600dc03480890c1601bc0508fb71caa033c0c389310115033e30680368143096401b80690c164dfc34a828d027a01143af82e30456258c8cf860c8113003c02281f100de01a401b85d701123edc11982af0cfa1a7c01f880b073a1ddc5538abd130e52bc54b4089801e0114034803704b212dc5de861d0c1a061c706919f0c1501be0348037201a1832034c2590d2201a4895806f051a0114aea818305220084898813d201a00dc303827d11ee4d7408391b920ad01be034912b006e08a480680452bb22cac3034069808a09340078069006e0114137806f05523edc7fb818b218a057c0008607066e165c7338f1d04261cf439d81cc80df003c0228337001e01a401f803d014205f402280890d2200dc12c826f1c0e01bc1488d29202a089c11485970b760b8ca6c8e8f1d0a0484745845f2de501be034800f007e00f4050817d1c0e1ec4022808921da1d7c0378691006e0964142813d224200048c5822b1cce058c067811f21c25a7a08fce8f04de3a149cf809d11e20c3474140cf8c0e00da050c045011243b43af800f00d201bc34880370bae00f412c826f154e2a5c067817b0f62028484087710e8a07040c68291027a44848c5820b0456399c74781cb02c61d2c39f819d102a165c1b28e84819f003c08f40a1801e011419b408980d21a4412c96b3051901be022801b00ba5754448824b031652f2034c00f008a093419b80692baa3a02034c2f3008a0934007833704b209b401b8691001e09640c38589128e3d8428a88091d1500de12c829704da00dc0508069244221bc1004069852e0964044800f006e028401e804500063bbc64e806903c2060c0378e8d047e235c5c888ff126a5182037c06f0ffa33ca044c03701420a5c007803d04b20114a688813000601a40c486032bb2023c5ec8db9177e51ec15c8e0a80d3)) (q (ReplayFast.packedGroup 6 0x38c5968b7514e206a437480451836031431280fd04aa19e43b2876910061d74415918d0d3e3fd424582770bae13bc7ec8c02818b17d4857404785fe01c402380e3165a2dd45388c15035209543748045269e306c601835b17e2126c5b1923109de0314942404785fe01c408c880b0eee011c5ba89f1182a52bc0e68baa808f002430f804680e301c42be81b0835f0a5c7eb407183e206bc038419585fe283c3108195267629ca0f8c679007a003c02285f303e22cb458182af05fe05ec01c8a8a83e300f42f980450cf206a415782ff02f607c45208039141d07c602281a905fe02e4157817b0ada00f42f986790ce20024920880b0eee0bac4e08aad194610920d7c2af030e04c61b780d080e33f5c80e81a9052e2cb2004c071001204c416681af203a2eaa0d7c00900e23f5c0f881af02620b341508bae83e3002403881b19fae0a5c0714131835e002403889f113ea038c0988bcf138104c60d789f500e227c40718119100e1b944bb80090596263425781310c4a542402641af836206bc0f6c299158a003a0d7c3b30d3606c40f881af001106c60d883b313e60b345d641b1876606c40f6853b138107b61d981b100e20b345d581ed04f205eca9041ed8dc62c0a0d8ca41059a25da004d67503620b245188b4503da2de460680090cbe3c4457a41ed83620b24518807116ea59d45a288c903da1afc33c80e30bde546c0bd81831eee418c2b08b7703e6293430a41b183da59d403886c10d7e21544bb89c113e206c44fa80e30bde0964a8d817b0306418c4f98cbf13ca50cc4ed41b192ee3034004865f1342064c4f94071836259d40f682ff031207e416489c100e227d20fccb4500e22de20f6c1ed131a0b2454e41ed858e0b3c4d841b1840a06c44c689770596270428689a103f207c44fa81ed032600220fcc1b112ee08144c682cb1382011411d86bf032a4cec0f641b1840a0b3c1668aad0a1a011454581f915c20abc71581b103da49a46588ac7065a125c56841b1941e064c0d841f9859e0b34556869b0cbe07e40f642058312167a0fcc2cf059a2b845078aad181a00240c98a8a83e307c416782cd15c2197c55641f1931a27d4165865f138107b656f82cf13e5079e4a68020839b072c910951b0306008416c894d001d072e28692212a36060c14a81cb011e067c18082470b71072e286951b0ae61a540f98cfb0c36036c8fa96fc835309bc071814b03522e8c03084371d4e2714273867f2341056e2bd81dd04c6056cb2f9362835309bc071814b04de1a6c52285f5215e54ac3128bb72b1e15ccad1414baa5609bc071867f0d36072c0e682cd03ce052c7fa93971966465c41188251056050c3b1875d0eee559c1ea8b0d03c207b4ac781a91f760b042fa83a5146907b60e381d71eae2b4a0a5c26f01c6072c0f381cd029654bc0a195bf09de2c3431d8f6703531a6c100848b0351052e33f876d27fe052a0f3c26f039a0b3433f82eb25924b1c312814b84de073407184ef0ede0b3433885f50b52052a0e6c0e31395072ea95826f01c619fc338869f215e4abc400880b0c4a1ddc0e582eb132226d4166950913f9072e0e5834912f5072e2778625059a18dc7fd814b8296140c53841a78cf2371458389a5059a069c54791b90cd645ec31290af018e4b1a0d3cdc5160e26943108679059a2d2483941a38c4a15cc1558ccf18ce185a0ccc67514c5051ea15800e818f18ec3208d6c80d733bc76b403d818e066401e86d109660a9435a868d00d623445eb406b8332031c01e86d1054a12cc35a868d008a2e3c0078b17178a275427382cd2d5607c40a884fd1aca50a49cb8b5901f2050c01fcd970db500f60078045007a031c0a38b8b11ae01ac01f81a3034e045e12d84ad054a488c3628daf022d070e1528bca834f26ec27281a70fb206be12d8e62834f07c427a867315fe1a14063868d0c3e4284312844a834700f459f87a700d600fc3398b8b1376139457f8685028e187c1e992350ed2068631280fd81fa55ea035c03d171626ec57f88d7028e031c2fd806b167e001c4e881f1171210f46a987b680d7031c0a39549007a235c035818704b632fa035c0c7028e09c4aa485fb0d1a38ac69f403d807a01ac1748147018e06840f387d88343051c06382a5047e01ac16682cb05d2068474082df04b6398c4c341a1818e0a94174903523ba070caf8406b80d6051c06382a5007a08b411f83471f0207b4454406b828e01ac063861f0c4200fc0f38a8480d71afc1748147018e1a3434281a12aa617ec19b806b025d06860a3825703ce031a0a3c199008a2e3c0a3803f0ce62f7430f8f2d13a905fe33986232891051e022819917ba051c0f884f5162e2e3c65989d4828f05fc0cc80c70da62e3c487822d178a19d48f58ac10312031c74d814682ff05fc0634199833200f4022800f0a762bfa0ccc03d04de165c00980c682ff0a94b5540c782fe031c022800f0fb2038c129417f82fe031c007834482ff031c022800f05fe0abc01e817b02fe2a9c57f867f152255e431288012a161d3c817417f818e00f42fa906d1142202a063c0451722003c01e8b19047e1a1437181e313ae0b349638ffb0c4a1dbc2b987630332542c0e38f5716b605fc8bd8ac3037e05ec0634199807a01145c889d7059a3fec3b7803f0c3e25745e3417f82fe1884561417f9226) (q (ReplayFast.packedGroup 6 0x55e5d08a3f0bda055c0328de51996266c5cf4157974202f447285ff0eb214545cf82a51de5054608f8ba3147e17b430f803d02a22e84030822d02c5054601580bc823f02f48e5803d054a28fc2fb8061191a19d46de8aab049a31a470d8e8d0bf6019205ecba7005e28fc08f8aab017a2e8c99d93d900c902f62f480bd2609047e17f8ba3147e187c071811910022bcc08f4129933e192c03286250ae60aac6679314817b1f5c0be925f017a019208fc0bd20c6019205ec7d70bda187c2c2811f017a404401e832f00c102f63468ba10c3e15cc33989bf09ca56b4a8e8aab1686096c8b991b92cc2398c33782dd0179047e2f687d70c3e160c5d3906d0ffe3d8c08f839d0dae2aac7ff86c71686136cb5d89be823f17b407187d70ae61a5412c866f0afa047c30f8585065a13b421583e51fbe504c498411f801e047a017c00f005d006616f8018821b431447f835281830964a8d8295218a4dfa050c2f7123d022e2758008805f00bc044c5f3007900be08f82ff249619e434f88010f4600bc022824d0112022c74683151b29022e34d811f05fe492c01782af0d2e01140c3803d0b16182cb2e8cbf00420f3c04580a10181022634d82ff055e00f424e8129021a0222060c009049a12dc28a8e8901823bb2094c56d0a66182c6e1800881131f54004402fa0da1ffc7b188010f46047c17f82af2496061c132856d008a00f40978009005e005c24e8447065a1634044811f0ada163483688070e8e0abc0c3817b24960bfc022869b007a09343058cbf05ee0544094823b202505465558a8309fa2d8a094c23b195a40a2044c69b0c1632fca208a3e805f047c925906d0ffe3d8c097800905fe0abc0c382650cf200bc04440a5941602945084089a0da1ffc7b1817b0072280c7fa818109fa285465f8a0c805f047c925906d0ffe3d8c097800910161ddc4038747055e099433c817b047e00e484281c5005e04a47fa82eb032213fc279850105e20b340444129823e0bfc0948a86825f0abc48a91ba825300f424e88010f46047c15781870ada0bfc34d844728820cb4544858d06ba182a08fc0e3022b011434d8201035226945838b1f09ce0b34023906c804b0094a5a81be817315b48a8924b07a23aa4b2f8169127637e48d8409d9e0e00f203cc6010b1901c63128627046d017e197803c808f19c440087ff10161e3c7b187771fce3582009cf7b1ece241c31b893e8013011c152804700e22b1402380710146017c0238009160629040098bac80130274023800900f21a04313892f045a1b2c7b1899680f3027430f805f0ce6011c038800914e627cc597823f28d63e0479684ef26223a8a02fc09d008e017c0048c0d04f205ec05c87670da208b408a80792a4229ca08ad521175902e60238299158a01c204ec04700e2017c4f8809d181a0a645d58ac514e214ec60d409d94e22cb404e8013183502762cb865f0bfe04545d595bf26f632cc3b68c0309de3d8c25493791fb1011e02380b92746017c60e867314ea002404e8ae10c4605f40ab81e30ae650ec02a409d808e017c60e861f008e02e49d18c1900122fd404e9261180d0276023894b00e202745d780fd854203361ab8224818f1b5409440b9808e02745d784d300e10276023805f013a307204fc68308ae1b32038c04700e2017c60e8045175e02764fa8bf514ea19cc273962c80e300f402f8009054a01c404e848f093202e404f8c0324b2305205cca6524b229ba04fc03d0be200f419782a5066608b430f80cc813b0a94022800f007a017c0048a5b17e201842f88673013a1a345c3822d0046187c20f92f680e30a94022800f007a017c0388bf100c2276c04e86730d1a2e1c5af8022813b296c58d801317e501c601e800900e202747528580813b01c41528045001e00f4004809d138226847fd88550ede1db43eb8f63289a4d0c4c68625199e089204ec4e7007a01c4004858080e30a94022800f00be00244f88bab13be01c40a18149182a12cc0a892591b2e3afa038c0451756003c59682a5007a4e5ca9784ef0ede1e8c1c48449180610d434784ad0906036c6e9405f80be0624038833f2c9101c602f8189246e3a6c00780711c1e40dc19e8289004101c602f8189246e3a6c13682a5246e182c04e405f808e002402f807115c229d46538bf50cea386c99d81e280e3472c02fc009008e01c402f8ca70012011c038811f00bd01c6022800f14ea287c52080b90dce1a1496380c714e5017e022803d008e00240388aad175e17dc05c862100be19d470d8f39175a107c0ae8ba880e3011c0388bf5008a093401e8ac7047217dc8f5853b188217ec5f94071808e003c022867500e2002404f8a8b017214ec34292c715be031e31285fb0d1a04ba04fc67523d501c657086212891011e023800f01c607c2023d221018e027c02380710cf20024838861f0c422b7415781870ada4cec19f85ad15be0204371933f207a2a2cb39888f15b5031e04f80470012283c3108fd520ee038c0638a71032a07c204fcea5013e277c1578187008e01c40f8856d26760cfc11680c58b5a20b4b39409f808e01c40718119101626243bb839d2b6a209c86b8ca2808f011c30f809e808f03140048fd50232202c3bb80471d4a435c7fd8ca2813f031417f8009013e277c7ea409f85fe03140e6809f1755031617f80710012) (ReplayFast.packedGroup 6 0x49bc040809103a2260200bc573250e04b434a866f086a00e433c802d007608b400b8db320e500ee2b9812d003a435c1ea89b7250e002408c880b0eee0bac0ae40398ae6002468c8118802f04b400e89f68027004c17f80130072005c004883d007641b43ff8f63025d005e009801709e6014c044849f007a4cec99f8a6081135a2400b4053a332005a01cc0390026005c290803b20da014c01e833f0c4215b4052965d0011014e00b849f002600ec83687ff1ec600e435f862109ba0a0c055403b9cf20cfc0444039802e139433c8013007241dc93685d70ada46ac01e403980260b3c01c802e802700744bd801d01a64634400803b0026005c33895ad1426297c8cc8243001100ee069918d01a60074405877700a6291435e86bf003a325401d8a2281a7005c00e8c7c80a71ffc7b1801d1106004c00b8efd0486014c652800881572834a93800880270074009897b00260bfc00b8521045a25cc6ab8969093618840554013803a004c6ab82c905fe28d2009c0170a4208b400e8013146a28b417f849b21be18845024013803a034c009812d14bd004e00b8521045a007424d814b110600bc14190df002629a477e80fd1489052e069812da67600ba084d581001102ae92480ab0b8d034e00b8521045a0074a958a7d14c2034c33c849b086100ee0238118802f0074084803b002e29140a58a22802f00ec0178017007354ac99d80d2802f19e4157817b05fe18840968e7920da00e44008017140e25ba096c33f005d00ee084802f025a0abc17f8187249621ac73c803b142208b4338906d100638d44bc403b85421b540ac81f7007627a2096c02f003a134c53b4109803a00b414b8109025a220c4bd8a5f1a56139ca198a68825b0424a8d811910021e8c01782ff030e4cec6e381f714ce08b410f4109805a00bc00e8109148a4cec62e8a46821300740848a77003a25ec4418119100200bc0a18a5f17b23bf44ae4109805e0abc17f81872676371c74882af02f60bfc0168a110cf2007453b8039148500ee12d80210076156c4358355196a08749e196130211038e1018155040d035e6e380d712510076017801d01c604b403ed2212cfe2f64667807d129a024c4514143885613b41e78bd2825b00740718259021b488434a85730cde00c40108a4d1169007630f8143003a038c08c88010fae00b4137857d0d3600bca8d829502f643140c58ff723e21614000801b02be05b40968e710c0a1a540a887430f1a058c312810d28be39bc0fb834c82c700b47388119100e1b9415e8e73217616cc7364151823220043eb91f1100e1b943a3802d04de066c0ce823502a24cc20a1c39d003a038c08c87ff1ec615f4017951b0076062c16c82d7003610a48c78f18803b038c00e829d02310076071811910161ddc0a1801d0c3e3f520aec85d00c2137c7ea41438afa038cb3f89830f62438c0ad80208213128c70240d385fe285203bc0e303522c1a01bc48f0079001e01b8077177225840228a7f000e002406982a11a562cec024835b03ea011425582a10daa056401d8d710609034e03b8bb901a62cec14a80071e1a00240228037170227fc08480ff1b4a134c28a40d3800e3c34004803717022ffc38889fe800f01dc5dc80d318220a8401b8b8113fe001c03b8bb9008a258436a84e90962212a003c0071845034e03b8bb912c2034c0278b3a81a729fc03b8bb901a60a8402440d3806e2e0412a80771772011421e84ab26fa3f8c860404984de012201bc0771772258401b80d3087a050c59d825b054229fc8358e2b11f607220a1c03700ee0ab45dc40498092078a069c03700ee2ee44b082ad1676096c1508a7f20d639a47158169000200840c98194806f034c01b8d7c81a700dc6a08aeb13fe0b3c608868301a600240b18c231c3e4e0207acffd22e1034e4ff84e1182213f401b8aeb059e263a029c83303ae18648c98176806f304434180771772258412d8a7f01ea308c27a91730a1a46e416a8b3b01f21b3402988230dc6060c3dd81e3211654240698009006e18b41248281036d03d603b90d7177101de4ff82e900ee050c61180f519662cec14b818d15d605745c08f1b1fee3eda0c6c077028603d41748c2319662cec14b800f1d5e25845ec801f17fe457c60889991b8d050e1748077031a050c1e28b80831b2bac6be8d4100ee002427082cd0319058e4b0807717721b540ac816315d60114258846505a6091c183416380ee2ee465581e103ed01de0b181b113fe0b3453f8bff12ba01da0c6d39314fd058e1748b811c46058c0c641b1848635f20d1d65f00110656a1b81e2831b420411f8a7e82c71db47b183d1227e3044341902a82870024154896113fe13841a881430d0a4d9448c8b3a828700244ff84e117fe10e407f814309de509a0a1c2a9001227fc270835117722014253814314fe0b142ae823f0a763dc421592c703c63f2c00781a282bb2ee453f82391a82188417789fe82af060c83541518422085c0e041299d9e3b2425d8d9a823f2b341dd803c817b047c6e080bd1746047c4728261135d02f651f811f135e047c6e080bd125e2e841218b9f1bca01941528061158a469c01e411f823e2e8c05e8a3f02a204a4988901109de3794032412982a2047c5d18a3f0bda187c33980bd045a1fe418d87d30e8a1fa40ab8aab18d205f40e0818d0251)))) (q (q (ReplayFast.packedGroup 6 0x10e2b680788083138c49b401d8a46168a00bc673079100562bc832a802326ac0044005a2b606c2001c1d1045a000c00380b9267600f42fb801d0d7a1b0486b801109ce001405540118d7a1b040978005847e5062001c177045a491c0f7857d0bda05dc1e8822d09b61af416889ab02ba0934001842b08365b1c82d80810162487ca8a8005036a18146da96c30aba189427786ce800b485caa38f7902de15cc34a8f5c800715f411681770bda136c306800f00061064217854b00220014948928280230f44923857d065a3e343f5890b03625b0c2b98c611932040c0a24003807a0b441e891c91fbe106cb63801505fa3e3494880b300060c74667827b0369001626d822d03a2004400b803d000a183412f4005868605dc11680b9003a15ac7288005276216cc2e1913f087a4bcc2df858c802f00f408f82731b1e31e4306858b0e7205e4222824d035900561b196512179004600a822d002215346804011802a08b4213803d02ee136c0088063079a0f5c17d90f11f8a10f413f89231f6d005606f8014802344fc008401584d600541eb822d02ee005c20c84db0d7a14f426884410682344400e8fdb1a5d00767668176802b05dc1168017007a136c00a826b04ce423c29e91831941005626d94e5007a05dc1e68fad0a8a1834420908e8023410cae7801109a9001605c933b02ee08b426d8005002a489c21e869306be09fc9de8020802b15ac99d8fad002a16542c683e504d216dc6384015a6762a6c02e833d2ca2020c04988410029005e89f8509087a129c2404015a6763eb42ca801725e60e5c81e85bb09aa1344082801d0cb1001605c933b007a074476e80ed19720104021800519ee03c40a783e306e100160bb822d0a4203a46f68113220e00540938d691e6a3c042848004802b044c00a41d1825a139c01740b983a205dc30580b883a305dc19f965c839b17ac01e41c981c6005c21d40cb8772032c01e404986fa00f2009c0130091001e00980068333004c0cc4071802601c2079c01301e506fe0098f028377004ca4c41b780260e62080c013020106c600981e2835f004c63d41a980263bfa0d3c013199106760098f168337004c78741958026380a0c6c01309f105de0098ca682c7004c6be415f802608520aec0131e29056600995da82ab004c43341538026249a0a8c01311e905360098bec8297004c5b8414380262d320a0c013176904be0098b9c825b004c4bf411d802627ea08cc013132904560098b0a821b004c59141078026222a07ec013159d03e60098ae681eb004c55a40d380262cda064c0131549031e0098afc818b004c5b340af80262a4a055c0131391029600989b8812f004c51c408980262b6203ec01314d901de0098a1680d7004c52440538026289a023c01313d900ee00989a6805f004c531402d8026278a00ec1d31275005e19e814c802700bc009801700fa488400981190ffe3d8c4008017003a19c4a95804d132600b4116878f007604bc574403b802e54ac009804d132619c408c8801005a08b43c792210012011c2b6803a808f00745fe91991b6500ee004802f045a046440087bb002e0abc068888f078604745518f52805b005c009952b009a00bc86b802d0ada0abc0c3833f018900b61268013005a005c00e869b0c0a0f541d74013805e004c19f81d51e75004e0099501002e007459c81a90706148400e80170d362ff4aa091990012005c34d95670d39005e096801d0d3602ac00b806b231a20043dd803b0e16456a01dc22d07860f440048d051bcd005e096801d002e02ac6c180a50076004c02996c3003a04542698aa100ee277c023924080a704b400e8017022a10ac05282ab0ae649bc01d80130c4a18bc04483d12cbe106c6ae81fd00a613bc0a0850b012e02bc0dd877480a70224096801d002e045421583d1083600ec02940898c5e04b400b80a5055615cc93790d7011102ae052812d003a005c08a82ab0ae649bc01d869306b614dc31780ab0856363427684a3018e0222055c0a500761a4c096801d002e04541ad85370c4a004c05580c909362c3485740c9803a032456540ab814a00ec349812d003a005c08a835b0e1614da052c12d04b602ac07a80a51ffa0b0a052c57324de0aac0528097003a1a6c86b825b01f203f47c9806b231a20043dd80d307a2056c66c40fd8ae6096c349838f0cdd03d609680ab05aa03d2069c009045a341425f922517d102ae096801d002e04540558d63003a06a40d38b1f164e040c2488c5f001102ae00b812d003a096c01d80131f4202ac31281a901922a3a055d6c3020d02962b9926f010202440ed89808077005c2b9910b0076542431781d71af616d201dc0130bea41b43ff8f630cf204b400e8017022a00ec1ad8693007215cc3658f6b0c4a36040d2403b8076435c096801d0d3601ac8c687ff1ec6402c096801d0076435c88587591a0900ee01d8017025a442c15580390113002400e8115035201dc4ef8af9134a2c7c4c281531aca13bc5998b2706b63f0201dd10b0eb1005e12c802f002e15cc34a866f0076050c52696c30885014e82e9148807704b400e810d002e04643ff8f630ae6004c01d92d90c4a4b7c0648ad515c500ee116810d002e15cc34a866f086a046440087bb025a007400494131a0a12f41e181af1931005e2b993f924de2f6400b40398ae6) (ReplayFast.packedGroup 6 0x1433a8d4102a60612002c02500ba488400a800503fe016a002c025008a00441e180350046001420c805d244200b41f34023804a488486b805d008a0564011951b03960b640f340238d0a195ca2980f301a600ec06381f90e2d001600883c3000a009402e92210466001c01a800302b2207c0119234800b18943138004802b00949108329008a0054336906a805b0ce401040238bda069a008c1d7005a00940118011011601740018045244208cc0938007006203cc01b800b012e00e40dd82a1044a3b846b98206807307e40748de5007206c201bc1590592043a016c02500460044045805d000601140ac802d02aa04b4052811d024e00c401d86e3021e06c401c915b01d2189448680468063072c6bc82268047009402280350046134c0aa802d004a017408e84f305c21f04414932b1fea06c401d829503e600c462c8ee0806b009486b82028047009486b800302b200d401180c509e60b247be821c806b009401a82c9001602c40a582a1008a4884066403582b2204410887b901fe0852012c00302b200dc030802f047e009406281a102ea420431286531a821dbc122950a804b00dc030802f047e00b4166800303ae03f401a802503621b9c14b810c804b000c01b8061005a0b3401781d701fa019c126803502c605340ac857300be05ec01280cf0219019e0ac8d412725017e2b996b10b1e003c07688db05ee037c0788196806f000c0ac8675006e02ac0968175014a075c8f58118806f19d4001815900e600dc0ca81430d861e3c3b4882300ce017c0bd809f00d5017e0ca814302b2000c03386750f1e208c02f806b830206c202fc06b00e208d412080030cea05643c788230d861da42b9809f0312001c2f687151f66195432e83110ace0cb402f8331014e186c1e1812701fe0842053c151038e07fc158967301f654dc0a04071800619d40ac878f0fd21b0c3b487f90e8a01ac0a889650362027c0bd8189000e17b438a8fb31e72070432481c50cba0594188833107ea085c03880a71c65027e2b980e3038e55ecb3f811480cf19d40a1806b01ea057470d81b10ae6019c0bd817d000e5ac4007810f0229019e33a88110f723dcc03381c7087203fc4d184c2806f01ac33a800303ae058c07a818d049a057405e8e1b1c6a06c43d2803680cf3dcc0e381a2806f10dc01b8067089a0cb42b986750f1e208c3419235013e1894083817b06963dca083c25b04da164406f942f000d01ce33a800302b201cc0eb8deb0cea47ac03b4073859a19d4001815912ba1b0c3ad876f10461da40e4800f04b2000c16686c30ed23fec7c08097036e041c0ae8181036259fc7b484b117b21a5499d817b00e638bc00341c99ff647ac04b805303021a141d241a180c200b4166800302b20314017823f045e05d2018c25911c200c465f419b812e066c2f1933b0361043e3428109042648d2084c685102248d482981a08207049c2b9915b0c3618940e38d6681d304240748103011610b409381091a8e043a0b1c1d702c506a609380d082b3056430f8007035206160c282328353072430f80070c4203f40d48045267603440d883c3265a049a0fcc4ef09e604220e4c1f90392187c003815900ba08ca0fcc1c90c42435c07c41c9839206a631080f50352082c0d4815d0c4203d430f80070d7a1afc99d800f015e4e0c7fd862500e21dbc8ad81c70f760f0c093876126ae07e40b180888393187c003856d02b206240e4423383120c9a0c2c56d1a9e06147a34227840e00820f8ced91b3a12ec76941cd89fa019201ec1cd036a00f464b41cd83e232720b7c16f039a0a9a102c08b07d1075e0eb922102b6016a0eec1dd02c61434119822704720b3c102803a847307740b18233044e143411c423383ba058c286823300ee08e610280ae846707740d881630a1a084c00182330472386c0c98675021908e63108681000608e2119c1dd02c618840d8850d04261a0412d8643000608cc11cc02f046f19d491a42339c3608ec619827518710816150801282c707740c6815d0362096c87182330cea0814310816301ea15b40ad86e7126a02ba119c1dd036200bc29d8060840b05740c681b1000620443fd8f630dca081431386492686175cab38d3500a50816001818d0ff61b944b241dd84b650dc34985730cde02cc10281dd21c60082102c25b040908a601682cf01f9089e03b82cf0259088609a814e83df07bc76a8177192507be0f781d5192d087e04a929d0675087615b84c101fe00b210ac00b05c20312109c6270361084626f9340841714ec0d8420781ae045c0a2410f8206043c45e42038406438c12d82a1177e0892101c6d70d8e080c0454205abea5574161420384b6075c8dc95f52ab908065239521148907f6a5b808d1ba6291c7a1897c806f00dc03341f98c4203220fad45919ca10ca0f8c1db1dd100f61bc803c83df0ddc01e41e386ea00f20edc37b007907561bf803c83a70e1c01e41d1872600f20dac381007906b61c5803c82f30e3401e4177872200f20b7c5f70079055e25c8442829f12e428d410b8972042a004c4d50011051626b8008825f1364004412787a2002208bc3cd0011044e2668008821f144400441038a260022074c5090011035e2208008817313a400440b3887a0022058c48d021d01e606b800e80c7438c08b405d84ba055a02bc39f00ad)) (q (ReplayFast.packedGroup 6 0x1a3cb5580b30d8a04140a281171246393a01ac091004a004c76085290062115c06c8d3a8063019459286e314cd007e04a8081004a00442198c8f02ee3af200bc1d31d79001e01b8091006a007c04a8025029e3b0400b802f0062273c0858dc9000e366201bc01700e9001e0018025003212b475f8529000d007e048955d0db5005e001802f012a02040128ac5000a004400b843305be323c75e81d303a2076c75b801f1d85006600c8193039900c600180371fd6024404a8025029e00c47608003095a3afc6218025045a3fac0408087139e3724294830b160a47ac11f853b151a3a0459a8225216a086c6d89436806f024404a8025029e046c7608035805e00c616f825b2aba3e82017c3b3000500b660680028057000c72e800e804b24bc0014023800252dc01192fd1921008e01181b3193606bc64940239d0a06bc745401fa0923ae200dc1af1d81005e00180170d1e12b4136866d0cd6097400d847f244251d4010859306be076200dc003002e12b40088045003e03dc06a801b2042053a00fcd090441006e001801704da19b4256868f0022011400780db08f603540a78095082a087c203929d03de07f200bc0050022011400782df18b2005c760801989fa13cc533401780063d2c00a9075241e086c00f868d02ae4a7200acc8f1c2206e4740401180224d2c0288003002a4a4403d80170d1e496425696ab0d8a006406e952d10fe120c898883906825a1200cc003000a01fc08292590d1e020c03d90d3029e02cc00c80dd10fd006619088851035005e00180b7010601fc00b8cf5226602e40f4401781de02dc03f9291001e011400282df0aba03740828019002e3eb417c4019801e011400282df1bb9005e0078045000a0b7c0de921913cd00560018bcb0d760014022800f01ba03bc0288fa5010633d4b078eeb06d20062002c045001e438c12d8005002a005c948805101de01fc05d886f01963e84aae95e5252e081200bc003054a001412d8045001e005c00d94d3017e1aec8a3401b802e000c1528015000a008c00d86b307b2331435d800304b60a9413690e3008a003c010816903ea45c200dc00300360a940028045001e438c36881f51d8621bc0b740238006006c152825b04da438c022800f25821b4486781f501b245c468081690d4e23c200dc0050386000a00bc003054a00540028017007a3b6a00bc003054a001400b803d00060a9400a8c92802f000c1528015036a074476a401580060a9400180051796000c12d826d000a011400783a321c60054346836928ae55bc041805101360e6a00ad1312d2e4ec46aa40058006096c022800f000a1abc354826d095a0054b4f8f37012a05a46bf40158006005c00286af01d603bc007804504b6038413686a9070a0e8c00086ab21c6027400a8fa11fa20afc010801b07b2035c28f81e303e10056001800504b61abc13686a9070a03bc04e801701d6003c02280e1074600048a5801b004600546474023800600142598045001e07d200dc045001e34f46488dcb1d9e3b1c092845f07fa01bc74181eb1d6d005e00180050d5e096c13686a921c619bc47f85890c0d00560f18eb8800b000c12d8045001e0014152801704d90016001825b21c60a94136801503122d440c388410b16162466680a100361b1c3529299114a593c04180510009006e00186c50d6a0dbc6624015802a00ac00140158006096c152826d008a003c87180151afe05a4a8a802100361ad41c292990d8a0faa00dc25b0cca198c7ca4017802e1a3c03180d50c0e3e841c790f6802f037406d9043007d005604089cf00a203da008c2a50005001e118954a800b01242c5811e800700940228005002a0a54003933b0362189c00186750332311c07e960f223608ec61d4003804a0114003933b0362189c3408011055200140af800302b248d2003c025002a546c0bd8259052a0044154800502be000c0ac8007218a062c00b801b02da013c0d881f701821a5414690fd086a008c0ce8f1f2339008e0128005002a546c0c5801b04b20a5402787b1000605ec00882a902be001c00b81b1018205b48628695051a43f40ab81590e2a195432e8102802b0044154800502be000c0ac8023000e0c6c1e987e90eaa005405780530202192c55d85ed0e2a18940e38b20802b0044154800502be000c0118d41002a06c40ac8108804700540d8867b0049005631380110006001434080150bc61b8c057810d058e19d472540158022000c002815900ee00bc1638236802702447f94011802219d40018025008a001486b92210046056c00a801301f204741678e1b169e00840d881e50315004e01290d7002a00b40094015800a077403e8a59002900b6012804502b604c2009c00503ba0094003802d03621084009402d800a267c6f284f50111004e00385ed004a00140ee90d70cea000c0ac8573002600b404481bf002900b616780548047009486b80110cea000c022800502b2025c064819b001608ec0118007133e06c42b9817d02be0152011c025008a056499d80d1035206c41e182e10f7e259200ac00302b210dc8ce8013004a00140ee81f702b20b3c07c81bf0081004e012800503ba07dc0ac8047112a010408e4011818a0094286810d000a0114114802f01fa054c001815905422d3c009817b0ae600446a0819d00a900460f28840800b) (q (ReplayFast.packedGroup 6 0x67c148828d027a002411590572b5e3cba004c001244200b40078e21010a3604004918a802b00ac000401180060004007941f0bfe534413c400b8a7654845d84007805a018429d804d17fa01645b24005800600040078ac5000600140008279030605ec8068ead001600b401295d900f20a9c30f82011e5a25cc4288974800b000c000800f1cba000c0068001005a0934005800f04b21a440128279031654d425a94d102ce001414880db1ba636fc003823d0431003600181ed0001002e0018001004a002c53b800f04f205eca908ac514f1002e0018025000200b45218173049a28440ef822d0051001e03080bd091a290a002c00510a233c405e400580c205244b9400180020014003802f2baa0b9416f81391f6e096cafa8fd10013000cad7886b0085000600180050012001c0128c43001a06ac0008fb7005e12d4116968700162c443f18f4a801729e4523896d14fa0c0c84e400180060034004800b00ca004400280070002005c25a8ebf002a1234740823f00c1005e00180a300090006001800d0012002c0088007035600040198005004a2cd40c78191014600945d9823f1d0244a4a9d903520420944b21824d03f63af4762851d013237240f08e6b07ea1d24760400b80060044003800d035600046218005001200947f5816b045a005c0368bb30c3e05fc0ba8ae522e6002a00bc0030952507c7f58015026e3e6c07387cc802b44a4b2187cc8023000c0068c43000a00240128a2514f200447f5816b283e12a41168a4714fa3afc8f5861f043200748b982c5146d00460018025001a002453c800500ca12d44a98a60801b000c5628005800e05c400680050012001c00b80191d6e000c0088c8f002a556475c83e103aa06d475f83171d8500660028011191e06b40f181d302f23afc75c8ebd1d8609a402b4017800200446478045004a005c75b81e303a63ae475e8405225210cc05a8020802f011400a912907c6008200ac011191e011475e817703a2076c75f8ec31d72320488190212b61003600180050022323c00c8003000e003400280171d6e007c000868d008a0024012912907c20f8c91580150042009c2fd8b510ad635dc67f402787c6339c0088c8f1f1a07845a9402199ce3a040b08e10803f000c94981a52a92579200ac0050022001c09b80152526000200bc003000a00440108c8e801b000c0028011191e005c75c800d003e3adc010c1ad0095007e00180050022323c00b8eb9001a146400ccebd02ee012a00bc003000e06ac00080050022323c0228009004a07540f181db1d7e3af48948137095a048a006d4572ade005c75b4009801200140038597035600040068ec529fa16747328ec3236a181a006c597001a104c318400d8022323c2cb8eb903b6102475e40098006001c2cb81ab0002009400484511fd6498ca0f86c5001a3fc400c89451d8a53f410b8359074e449c1d0847b029e22f46478eb71d7a34ec04c94fb07ea3ccc3768d990ef2044c6998eba8033165c0498121027604fc09a90350c62366469d8dc91d023b14a7e80c30152083c1d0806907ea3af2006c00300123fac003820d001a575417282df02723edc7e88020801b000c2cb8009001a12a4a0f92631fd6001c0d580011d8a3afca7e8ec106b20e9c89383a10802323c75b8ebd004e149c2988f4b026e41ecb42400d800612a40b58feb0d1e114400381ab000200cca9d86310812024c6728359081e3af475f8ebb1d823a0499e847f0c36149c056820f016656bc095810b1b3100260018597000e00c401b8111001218c467284150826327a004c003006e044401880070b2e06ac0008025003e54fc004820908221474a378ec51d7e3aec87281211b92085c2ce83fb1d6e003476183a7191d00260018597006200dc00f953f0222001c00c90431986366475d8ec1097604bc004866517c900660188037003e001c2cb81ab000200d42ce80191d7e34ec22b8ec08033000c00381ab0002085ca9f8111004a3394172836b21ca048409c8133064604bc09480191dda3bcc7708dd5074e0fec00684728033006408d40359a963bd422b8ef0803f000c08880070b2e06ac000802529fa330c104801e8063000c2cb8035096a000c0038025022218c4018840919ca105401f40358006001c2cb81ab0002009401c8037022200ec6618031006a3b147608ebf0b3a149c76183a11d7900e60018039096a00ee00180070b2e06ac0008025022208240188ec529fa16742088ec328de0e843e64039800e165c0d58001004a00d4a9f8037006200e401d859d007a3bb4779852f07423b9a01ec5290a563bbc1d08ee480773bc42948ef48073000c088800700763b1401c8dd88077000c08880070b2e06ac000859d00760e9c1d080e5007a00fe76094171d7d00f60018111000e51641728251024204cc9908d0b00de316a01dc0071d86375c01cc13305c900de25a8002806b000c00385970356000401292d1006253f425a800300020444046852905ca04cc6e685a11bb1007e000808d25a2115c9eb4007800e088c1158e20800b011400282de800f000c012802f139e372400391711f6e00140b481cf096a2b140c58ebf2dca00d2003c003012a020401280070022323c00f8ebf095a10cc75e81d303b63adc8818eb8800f000c0178025139e37240038091010e12d45628ebf006a) (ReplayFast.packedGroup 3 0x3054a000c000800f158a000c006800700220004016800f04b21a4401284b50012060caec8d0711e2001480a920d1d7e3ae475b80130035001600180010d22003412c80090306004401695d911e2341c00784b5000e00140128291051a04f406e811f29863e0c0114009801a000400a800702f60094002802d218a002c004400da2560002003c003002e0044012822d000a00040078009001a019400a9015096a3afc24680068013000c00082590d220a4400480e1028d0026001800104b21a441468291027a00ac016804d20ae002200bc003000200b412c86910b2e005413c9221011e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36329 : (runProg 6 (evenMask 217) (s36329,get4 s36329 0) p36329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h56 h63 h64 h74 h76 h84 h90 h94 h102 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,(R Z5049 u78 78),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z5781 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2706,Z7494,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z321 71),(R Z4167 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1378,(R Z5185 u84 84),Z1378,Z1378⟩,⟨Z2237,(R Z6830 u31 31),Z2237,Z2237⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7688 u28 28) u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z621,Z4480,Z621,Z621⟩,⟨(R Z1653 u94 94),(R Z5433 u106 106),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u63 Z2417 63),Z7033,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3380,(R Z7781 u31 31),Z3380,Z3380⟩⟩,⟨⟨(R Z888 u26 26),(R Z4922 u78 78),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1828,Z5575,Z1828,Z1828⟩,⟨Z2581,(R Z7298 u31 31),Z2581,Z2581⟩,Z3641⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3881,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u71 Z1167 71),(R Z5095 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2050 56),Z5838,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7557,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4235,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5229,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2267 u12 12),(R Z6851 u31 31),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7714,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z705,(R Z4571 u106 106),Z705,Z705⟩,⟨(R u65 Z1698 65),(R Z5468 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z7216,Z2454,Z2454⟩,⟨Z3451,Z7814,Z3451,Z3451⟩⟩,⟨⟨Z958,(R Z4958 u78 78),Z958,Z958⟩,⟨Z1850,Z5618,Z1850,Z1850⟩,⟨Z2632,(R Z7357 u28 28),Z2632,Z2632⟩,Z3707⟩⟩,⟨⟨⟨Z157,(R Z4062 u78 78),Z157,Z157⟩,⟨(R u56 Z1201 56),(R Z5119 u84 84),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u121 Z2126 121),Z6525,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u56 Z2891 56),(R Z7593 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u71 Z370 71),Z4364,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5253,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2319 u61 61),Z6877,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u62 Z3193 62),(R (R Z7738 u28 28) u31 31),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z751 71),Z4623,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z5511 u106 106),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨Z2486,(R Z7251 u28 28),Z2486,Z2486⟩,⟨Z3505,Z7842,Z3505,Z3505⟩⟩,⟨⟨(R Z992 u28 28),(R Z4983 u78 78),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1869,(R Z5665 u106 106),Z1869,Z1869⟩,⟨Z2655,Z7436,Z2655,Z2655⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4104 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5152 u84 84) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2209,Z6789,Z2209,Z2209⟩,⟨(R (R u57 Z2948 57) u61 61),Z7628,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 (R u74 Z576 74) 76),Z4434,(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,⟨(R Z1602 u127 127),Z5290,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u62 Z2358 62),Z6975,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3326,(R Z7756 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z814 1),Z4688,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R Z5544 u106 106),Z1808,Z1808⟩,⟨Z2507,Z7272,Z2507,Z2507⟩,Z3589⟩,⟨⟨Z1076,(R (R Z5016 u78 78) u106 106),Z1076,Z1076⟩,⟨(R u102 Z1961 102),Z5693,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u56 Z2672 56),(R Z7460 u31 31),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5061 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2013 71),Z5796,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2716 u84 84),(R Z7513 u31 31),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4183 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1386,Z5213,Z1386,Z1386⟩,⟨Z2241,Z6835,Z2241,Z2241⟩,⟨(R u57 Z3033 57),(R Z7693 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z650 u73 73) u78 78),Z4492,(R (R Z650 u73 73) u78 78),(R (R Z650 u73 73) u78 78)⟩,⟨(R Z1658 u94 94),Z5438,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2428,Z7187,Z2428,Z2428⟩,⟨Z3386,(R Z7793 u31 31),Z3386,Z3386⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4927 u78 78) u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1832,Z5590,Z1832,Z1832⟩,⟨Z2590,(R Z7333 u28 28),Z2590,Z2590⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1174 71),(R Z5102 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,Z5985,Z2061,Z2061⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7579 u31 31),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u7 Z342 7),Z4248,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1447,(R Z5237 u106 106),Z1447,Z1447⟩,⟨Z2276,Z6859,Z2276,Z2276⟩,⟨Z3105,Z7723,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z716 7),Z4590,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5476,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,(R Z7238 u28 28),Z2461,Z2461⟩,⟨Z3456,Z7825,Z3456,Z3456⟩⟩,⟨⟨(R Z967 u84 84),(R Z4966 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1855,Z5625,Z1855,Z1855⟩,⟨Z2638,(R Z7367 u31 31),Z2638,Z2638⟩,Z3713⟩⟩,⟨⟨⟨Z164,(R Z4071 u78 78),Z164,Z164⟩,⟨Z1222,(R Z5125 u84 84),Z1222,Z1222⟩,⟨(R Z2159 u10 10),(R Z6721 u28 28),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7598 u31 31),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z509,Z4392,Z509,Z509⟩,⟨(R u62 Z1510 62),(R Z5270 u106 106),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2332,Z6881,Z2332,Z2332⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7742 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z774,Z4643,Z774,Z774⟩,⟨Z1787,Z5515,Z1787,Z1787⟩,⟨Z2490,(R Z7255 u28 28),Z2490,Z2490⟩,⟨Z3519,Z7846,Z3519,Z3519⟩⟩,⟨⟨Z1044,(R Z4989 u78 78),Z1044,Z1044⟩,⟨(R u102 Z1899 102),Z5672,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2659,(R (R Z7444 u28 28) u31 31),Z2659,Z2659⟩,Z3754⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4130 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5159 u84 84),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2217,(R Z6797 u31 31),Z2217,Z2217⟩,⟨(R u121 Z2961 121),Z7636,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 (R u74 Z584 74) 76),Z4442,(R u76 (R u74 Z584 74) 76),(R u76 (R u74 Z584 74) 76)⟩,⟨Z1606,Z5298,Z1606,Z1606⟩,⟨(R u126 Z2377 126),(R Z6993 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3339,(R Z7761 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4904 u78 78) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,Z5551,Z1816,Z1816⟩,⟨(R u57 Z2522 57),Z7277,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3596⟩,⟨⟨Z1083,(R Z5023 u78 78),Z1083,Z1083⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z5755 u106 106),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u56 Z2677 56),Z7469,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1139 7),(R Z5066 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),Z5805,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2761 117),(R (R Z7522 u28 28) u31 31),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4208,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1391,Z5217,Z1391,Z1391⟩,⟨Z2245,(R Z6840 u28 28),Z2245,Z2245⟩,⟨(R u121 Z3048 121),(R Z7698 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z666,Z4506,Z666,Z666⟩,⟨(R u1 Z1669 1),Z5446,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2438,Z7197,Z2438,Z2438⟩,⟨Z3424,Z7801,Z3424,Z3424⟩⟩,⟨⟨Z922,(R Z4931 u78 78),Z922,Z922⟩,⟨Z1836,Z5596,Z1836,Z1836⟩,⟨(R Z2610 u122 122),Z7342,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3939,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1184,(R Z5107 u84 84),Z1184,Z1184⟩,⟨Z2074,Z6357,Z2074,Z2074⟩,⟨(R (R Z2876 u120 120) u127 127),Z7585,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4330 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1472 u61 61),Z5241,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u76 Z2286 76),Z6864,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3118 u122 122),Z7729,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z736 71),Z4598,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1732,Z5486,Z1732,Z1732⟩,⟨(R Z2475 u64 64),Z7242,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3471,Z7829,Z3471,Z3471⟩⟩,⟨⟨Z974,(R Z4971 u78 78),Z974,Z974⟩,⟨Z1860,Z5632,Z1860,Z1860⟩,⟨Z2644,Z7391,Z2644,Z2644⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4088 u78 78),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5131 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2189,(R Z6754 u28 28),Z2189,Z2189⟩,⟨(R u57 Z2933 57),Z7608,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z519,Z4403,Z519,Z519⟩,⟨Z1580,Z5277,Z1580,Z1580⟩,⟨(R Z2342 u125 125),Z6914,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3302 126),(R Z7746 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z790 76),Z4654,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1791,Z5523,Z1791,Z1791⟩,⟨Z2498,(R Z7261 u31 31),Z2498,Z2498⟩,Z3531⟩,⟨⟨(R u117 Z1053 117),(R Z4995 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5678,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2663,(R Z7448 u28 28),Z2663,Z2663⟩,Z3762⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4144 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1355,(R Z5166 u84 84),Z1355,Z1355⟩,⟨Z2224,Z6804,Z2224,Z2224⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7650 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 (R u74 Z588 74) 76),Z4450,(R u76 (R u74 Z588 74) 76),(R u76 (R u74 Z588 74) 76)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5419,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2402,(R Z6998 u28 28),Z2402,Z2402⟩,⟨Z3353,(R Z7765 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4909 u78 78) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1820,Z5557,Z1820,Z1820⟩,⟨(R u121 Z2542 121),Z7286,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3616⟩,⟨⟨Z1098,(R Z5030 u78 78),Z1098,Z1098⟩,⟨(R u7 Z1984 7),(R Z5762 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2682,Z7479,Z2682,Z2682⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1158 71),(R Z5088 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z5821,Z2030,Z2030⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7529 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z334,Z4223,Z334,Z334⟩,⟨(R u90 Z1424 90),(R Z5225 u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2253,(R Z6844 u28 28),Z2253,Z2253⟩,⟨(R Z3069 u127 127),Z7708,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z675 u10 10),(R Z4562 u106 106),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u65 Z1689 65),Z5452,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2450 u127 127),Z7202,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3430,Z7810,Z3430,Z3430⟩⟩,⟨⟨Z940,(R Z4953 u78 78),Z940,Z940⟩,⟨Z1846,(R Z5611 u106 106),Z1846,Z1846⟩,⟨Z2616,(R (R Z7353 u28 28) u31 31),Z2616,Z2616⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4050 u78 78) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1193,(R Z5113 u84 84),Z1193,Z1193⟩,⟨(R u57 Z2089 57),Z6445,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u56 Z2884 56),(R Z7589 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z366 71),Z4347,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1487,Z5249,Z1487,Z1487⟩,⟨Z2295,Z6868,Z2295,Z2295⟩,⟨(R Z3123 u122 122),(R (R Z7734 u28 28) u31 31),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z745 71),Z4604,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1739 102),Z5494,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2480 u64 64),Z7247,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3495,Z7833,Z3495,Z3495⟩⟩,⟨⟨Z982,(R Z4977 u78 78),Z982,Z982⟩,⟨Z1865,Z5641,Z1865,Z1865⟩,⟨Z2648,Z7416,Z2648,Z2648⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4095 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5148 u84 84) u106 106),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2197,(R Z6769 u28 28),Z2197,Z2197⟩,⟨(R u57 Z2941 57),Z7616,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z545 u73 73),(R Z4429 u106 106),(R Z545 u73 73),(R Z545 u73 73)⟩,⟨Z1585,Z5283,Z1585,Z1585⟩,⟨(R Z2347 u125 125),Z6943,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3317,(R Z7751 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z803 76),Z4668,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1796,Z5527,Z1796,Z1796⟩,⟨Z2503,Z7265,Z2503,Z2503⟩,Z3572⟩,⟨⟨Z1060,(R (R Z5012 u78 78) u106 106),Z1060,Z1060⟩,⟨(R u102 Z1952 102),Z5685,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u56 Z2667 56),(R Z7452 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4155 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1367 u31 31),(R Z5173 u84 84),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2232,Z6813,Z2232,Z2232⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7669,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z599,Z4463,Z599,Z599⟩,⟨Z1641,Z5425,Z1641,Z1641⟩,⟨(R u63 Z2409 63),Z7023,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3372,(R Z7777 u31 31),Z3372,Z3372⟩⟩,⟨⟨Z859,(R (R Z4914 u78 78) u84 84),Z859,Z859⟩,⟨Z1824,Z5564,Z1824,Z1824⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7291,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3620⟩,⟨⟨Z1102,(R Z5037 u78 78),Z1102,Z1102⟩,⟨(R u7 Z1992 7),(R Z5769 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2686,Z7484,Z2686,Z2686⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5058 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2007 71),Z5790,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2713 u120 120),Z7497,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4168 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1379,Z5209,Z1379,Z1379⟩,⟨Z2238,Z6831,Z2238,Z2238⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7689 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z641,Z4485,Z641,Z641⟩,⟨(R Z1654 u94 94),Z5435,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u63 Z2418 63),(R Z7178 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3382,(R Z7787 u31 31),Z3382,Z3382⟩⟩,⟨⟨(R u90 Z895 90),(R Z4923 u78 78),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1829,Z5579,Z1829,Z1829⟩,⟨Z2582,Z7302,Z2582,Z2582⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1169 71),(R Z5096 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2052 u38 38),Z5841,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u62 Z2790 62),Z7561,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4245,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1433 90),Z5230,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2273,(R Z6852 u31 31),Z2273,Z2273⟩,⟨(R (R Z3097 u28 28) u64 64),Z7715,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4582 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z5471 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2455,(R Z7217 u28 28),Z2455,Z2455⟩,⟨Z3452,Z7818,Z3452,Z3452⟩⟩,⟨⟨Z961,(R Z4959 u78 78),Z961,Z961⟩,⟨Z1851,Z5619,Z1851,Z1851⟩,⟨Z2634,(R Z7358 u28 28),Z2634,Z2634⟩,Z3708⟩⟩,⟨⟨⟨Z160,(R Z4063 u78 78),Z160,Z160⟩,⟨(R u56 Z1202 56),(R Z5120 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2131 u73 73) u106 106),(R (R Z6533 u28 28) u31 31),(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨(R u56 Z2894 56),(R Z7594 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4371,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5256,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2320 u61 61),Z6878,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7739 u28 28) u31 31),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z758,Z4627,Z758,Z758⟩,⟨Z1765,Z5512,Z1765,Z1765⟩,⟨Z2487,(R Z7252 u28 28),Z2487,Z2487⟩,⟨Z3506,Z7843,Z3506,Z3506⟩⟩,⟨⟨(R Z995 u28 28),(R Z4984 u78 78),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1871,(R Z5666 u106 106),Z1871,Z1871⟩,⟨Z2656,Z7437,Z2656,Z2656⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4114 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1279 121),(R (R Z5155 u84 84) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z6793,Z2210,Z2210⟩,⟨(R u121 Z2955 121),Z7629,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4435,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1603 u127 127),Z5292,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 Z2360 62),(R Z6983 u31 31),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3333,(R Z7757 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z823 1),Z4702,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1813,(R Z5545 u106 106),Z1813,Z1813⟩,⟨(R u57 Z2509 57),Z7273,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3591⟩,⟨⟨Z1077,(R (R Z5019 u78 78) u106 106),Z1077,Z1077⟩,⟨(R u102 Z1963 102),Z5696,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u56 Z2673 56),Z7463,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3864,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1129,(R (R Z5063 u84 84) u106 106),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z5797,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7515,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4184 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1388,Z5214,Z1388,Z1388⟩,⟨Z2242,Z6836,Z2242,Z2242⟩,⟨(R u57 Z3034 57),(R Z7694 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z651 u73 73),Z4494,(R Z651 u73 73),(R Z651 u73 73)⟩,⟨Z1659,Z5441,Z1659,Z1659⟩,⟨Z2431,(R Z7192 u28 28),Z2431,Z2431⟩,⟨Z3388,(R Z7796 u31 31),Z3388,Z3388⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R Z4928 u78 78),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1833,Z5591,Z1833,Z1833⟩,⟨Z2602,Z7336,Z2602,Z2602⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1175 71),(R Z5103 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z2067 102),(R Z5989 u28 28),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7581,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u7 Z343 7),Z4315,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5238,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u76 Z2277 76),Z6860,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3114,Z7726,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z720 7),Z4594,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,Z5479,Z1706,Z1706⟩,⟨Z2463,(R Z7239 u31 31),Z2463,Z2463⟩,⟨Z3458,Z7826,Z3458,Z3458⟩⟩,⟨⟨(R Z968 u84 84),(R Z4967 u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1856,Z5626,Z1856,Z1856⟩,⟨Z2640,Z7376,Z2640,Z2640⟩,Z3715⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4074 u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1229 u84 84),(R (R Z5128 u84 84) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2160 u10 10),Z6750,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7603 u31 31),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4394,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 Z1515 62),(R Z5271 u106 106),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2334,Z6906,Z2334,Z2334⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7743 u28 28),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z779 u12 12),Z4644,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1788,Z5516,Z1788,Z1788⟩,⟨Z2491,(R Z7256 u28 28),Z2491,Z2491⟩,⟨Z3521,Z7847,Z3521,Z3521⟩⟩,⟨⟨(R Z1046 u53 53),(R (R Z4992 u78 78) u106 106),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5673,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2660,(R Z7445 u28 28),Z2660,Z2660⟩,Z3756⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4138 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5160 u84 84),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2220,Z6799,Z2220,Z2220⟩,⟨(R u121 Z2962 121),(R (R Z7643 u28 28) u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 (R u74 Z585 74) 76),Z4443,(R u76 (R u74 Z585 74) 76),(R u76 (R u74 Z585 74) 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5301,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6994 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3341,(R Z7762 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4906 u78 78) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,Z5552,Z1817,Z1817⟩,⟨(R u121 Z2535 121),Z7280,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3613⟩,⟨⟨Z1088,(R Z5024 u78 78),Z1088,Z1088⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5756 u106 106),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u56 Z2678 56),Z7470,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1141 7),(R Z5067 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z5809,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2764 117),(R Z7524 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4215 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1392,Z5220,Z1392,Z1392⟩,⟨Z2247,(R Z6841 u28 28),Z2247,Z2247⟩,⟨(R u121 Z3058 121),(R Z7701 u31 31),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z667,Z4508,Z667,Z667⟩,⟨(R u1 Z1672 1),Z5447,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2440,Z7198,Z2440,Z2440⟩,⟨Z3425,Z7802,Z3425,Z3425⟩⟩,⟨⟨Z926,(R Z4932 u78 78),Z926,Z926⟩,⟨Z1837,(R Z5608 u106 106),Z1837,Z1837⟩,⟨(R (R Z2611 u118 118) u122 122),Z7346,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3947,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1187,(R Z5108 u84 84),Z1187,Z1187⟩,⟨(R Z2081 u120 120),Z6405,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u56 Z2879 56),Z7586,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4334,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5242,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u76 Z2287 76),Z6865,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3119 u122 122),Z7730,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z739 71),Z4599,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1734 u38 38),Z5488,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2477 u64 64),Z7244,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3472,Z7830,Z3472,Z3472⟩⟩,⟨⟨Z976,(R Z4972 u78 78),Z976,Z976⟩,⟨Z1861,Z5633,Z1861,Z1861⟩,⟨Z2645,Z7394,Z2645,Z2645⟩,Z3725⟩⟩,⟨⟨⟨Z194,(R Z4091 u78 78),Z194,Z194⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5132 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2191,Z6757,Z2191,Z2191⟩,⟨(R u57 Z2937 57),Z7613,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4415,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1581,Z5278,Z1581,Z1581⟩,⟨(R Z2344 u125 125),Z6916,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3303 126),(R Z7748 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z791 76),Z4655,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1792,Z5524,Z1792,Z1792⟩,⟨Z2500,(R Z7262 u31 31),Z2500,Z2500⟩,Z3533⟩,⟨⟨Z1054,(R Z4996 u78 78),Z1054,Z1054⟩,⟨(R u117 Z1909 117),Z5680,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2664,(R Z7449 u28 28),Z2664,Z2664⟩,Z3763⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4150 u84 84) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1361,(R Z5167 u84 84),Z1361,Z1361⟩,⟨Z2226,Z6807,Z2226,Z2226⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7651 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z591 76),Z4451,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5421 u106 106),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u63 Z2404 63),(R Z6999 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3355,(R Z7766 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4911 u78 78) u84 84) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1821,Z5559,Z1821,Z1821⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7287,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3617⟩,⟨⟨Z1099,(R Z5031 u78 78),Z1099,Z1099⟩,⟨(R u7 Z1986 7),(R Z5763 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2683 56),Z7480,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1161 71),(R Z5089 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2036 56),Z5823,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7537 u31 31),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4226,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u76 Z1426 76),Z5226,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2254,(R Z6845 u28 28),Z2254,Z2254⟩,⟨Z3071,Z7710,Z3071,Z3071⟩⟩,⟨⟨Z676,(R Z4564 u106 106),Z676,Z676⟩,⟨(R u65 Z1692 65),(R Z5465 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2451 u127 127),Z7204,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3441,Z7811,Z3441,Z3441⟩⟩,⟨⟨Z941,(R Z4954 u78 78),Z941,Z941⟩,⟨Z1847,(R Z5612 u106 106),Z1847,Z1847⟩,⟨Z2619,(R Z7354 u28 28),Z2619,Z2619⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4051 u78 78) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u56 Z1195 56),(R Z5115 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u57 Z2095 57),(R Z6493 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u56 Z2885 56),(R Z7590 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z367 71),Z4350,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1490,Z5250,Z1490,Z1490⟩,⟨Z2310,Z6874,Z2310,Z2310⟩,⟨(R u62 Z3190 62),(R (R Z7735 u28 28) u31 31),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4614,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,Z5497,Z1741,Z1741⟩,⟨Z2481,(R (R Z7248 u28 28) u31 31),Z2481,Z2481⟩,⟨Z3498,Z7834,Z3498,Z3498⟩⟩,⟨⟨Z983,(R Z4979 u78 78),Z983,Z983⟩,⟨Z1866,Z5645,Z1866,Z1866⟩,⟨Z2649,Z7418,Z2649,Z2649⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4096 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5149 u84 84) u106 106),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2198,(R Z6783 u28 28),Z2198,Z2198⟩,⟨(R u57 Z2945 57),Z7623,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 (R u74 Z573 74) 76),(R Z4430 u106 106),(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,⟨Z1590,Z5285,Z1590,Z1590⟩,⟨Z2348,(R Z6950 u31 31),Z2348,Z2348⟩,⟨Z3318,(R Z7752 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z804,Z4675,Z804,Z804⟩,⟨Z1799,Z5530,Z1799,Z1799⟩,⟨Z2504,Z7267,Z2504,Z2504⟩,Z3574⟩,⟨⟨(R u117 Z1064 117),(R (R Z5013 u78 78) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1954 102),Z5687,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2668,(R Z7456 u31 31),Z2668,Z2668⟩,Z3780⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4162 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1369,(R Z5176 u84 84),Z1369,Z1369⟩,⟨Z2233,Z6814,Z2233,Z2233⟩,⟨(R u57 Z3020 57),Z7672,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z602,(R Z4474 u106 106),Z602,Z602⟩,⟨Z1650,Z5426,Z1650,Z1650⟩,⟨(R u63 Z2411 63),Z7028,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3373,(R Z7778 u31 31),Z3373,Z3373⟩⟩,⟨⟨Z864,(R (R Z4915 u78 78) u84 84),Z864,Z864⟩,⟨Z1825,Z5566,Z1825,Z1825⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7292,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3632⟩,⟨⟨Z1103,(R Z5040 u78 78),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z5772 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2694,Z7487,Z2694,Z2694⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5059 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),Z5791,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7499,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4170 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,Z5210,Z1384,Z1384⟩,⟨Z2239,Z6832,Z2239,Z2239⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7690 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R Z646 u73 73) u78 78),Z4486,(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,⟨(R Z1655 u94 94),Z5436,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 Z2420 63),(R Z7179 u31 31),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3384,(R Z7788 u31 31),Z3384,Z3384⟩⟩,⟨⟨Z897,(R Z4924 u78 78),Z897,Z897⟩,⟨Z1830,(R Z5588 u106 106),Z1830,Z1830⟩,⟨Z2586,Z7306,Z2586,Z2586⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1171 71),(R Z5097 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z2057 102),Z5845,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2825,(R Z7568 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),Z4246,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5233,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2274,Z6856,Z2274,Z2274⟩,⟨Z3102,Z7716,Z3102,Z3102⟩⟩,⟨⟨(R u7 Z710 7),(R Z4583 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z5474,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2458,Z7220,Z2458,Z2458⟩,⟨Z3454,Z7822,Z3454,Z3454⟩⟩,⟨⟨(R Z964 u84 84),(R Z4960 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1852,Z5620,Z1852,Z1852⟩,⟨Z2635,(R Z7359 u28 28),Z2635,Z2635⟩,Z3710⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4066 u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1203,(R Z5121 u84 84),Z1203,Z1203⟩,⟨Z2138,(R Z6537 u28 28),Z2138,Z2138⟩,⟨(R u56 Z2897 56),(R Z7595 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z493,(R Z4383 u106 106),Z493,Z493⟩,⟨(R u62 Z1504 62),(R Z5268 u106 106),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2321 u61 61),Z6879,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3202 126),(R (R Z7740 u28 28) u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z761,Z4631,Z761,Z761⟩,⟨Z1771,Z5513,Z1771,Z1771⟩,⟨Z2488,(R Z7253 u28 28),Z2488,Z2488⟩,⟨Z3510,Z7844,Z3510,Z3510⟩⟩,⟨⟨(R Z996 u28 28),(R Z4985 u78 78),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5667 u106 106),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z2657,Z7440,Z2657,Z2657⟩,Z3750⟩⟩,⟨⟨⟨Z247,(R Z4115 u78 78),Z247,Z247⟩,⟨(R u90 Z1316 90),(R Z5157 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2212,Z6795,Z2212,Z2212⟩,⟨(R u121 Z2956 121),Z7631,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4436,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1604 u127 127),Z5293,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2364 62),Z6985,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3335,(R Z7759 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z827 1),Z4703,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1814,(R Z5546 u106 106),Z1814,Z1814⟩,⟨(R u57 Z2515 57),Z7274,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3593⟩,⟨⟨Z1079,(R Z5021 u78 78),Z1079,Z1079⟩,⟨(R (R u102 Z1971 102) u118 118),Z5700,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z2674,Z7464,Z2674,Z2674⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1132 7),(R Z5064 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z5800,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7518,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4203,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1389,Z5215,Z1389,Z1389⟩,⟨Z2243,Z6837,Z2243,Z2243⟩,⟨(R u121 Z3046 121),(R Z7695 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z654,Z4495,Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5444 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,(R Z7193 u31 31),Z2432,Z2432⟩,⟨Z3390,Z7798,Z3390,Z3390⟩⟩,⟨⟨Z917,(R Z4929 u78 78),Z917,Z917⟩,⟨Z1834,Z5592,Z1834,Z1834⟩,⟨(R (R Z2607 u118 118) u122 122),Z7338,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3651⟩⟩,⟨⟨⟨Z88,Z3923,Z88,Z88⟩,⟨Z1182,(R (R Z5105 u84 84) u106 106),Z1182,Z1182⟩,⟨(R u102 Z2069 102),Z6001,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u117 Z2863 117),Z7583,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z344 7),Z4319,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5239,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u76 Z2278 76),Z6861,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3115,Z7727,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z723 7),Z4595,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5482,Z1712,Z1712⟩,⟨Z2467,Z7240,Z2467,Z2467⟩,⟨Z3469,Z7827,Z3469,Z3469⟩⟩,⟨⟨Z971,(R (R Z4969 u78 78) u106 106),Z971,Z971⟩,⟨Z1857,Z5627,Z1857,Z1857⟩,⟨Z2642,Z7378,Z2642,Z2642⟩,Z3716⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4082 u78 78) u106 106),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5129 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2161 u10 10),Z6751,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7604 u31 31),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4396,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 Z1516 62),(R Z5272 u106 106),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2336,Z6912,Z2336,Z2336⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7744 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z780 u12 12),Z4650,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1789,Z5519,Z1789,Z1789⟩,⟨Z2495,(R Z7258 u31 31),Z2495,Z2495⟩,⟨Z3524,Z7849,Z3524,Z3524⟩⟩,⟨⟨(R Z1049 u53 53),(R Z4993 u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u102 Z1902 102),Z5674,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2661,(R Z7446 u28 28),Z2661,Z2661⟩,Z3759⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z4139 u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5163 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2222,Z6801,Z2222,Z2222⟩,⟨(R u121 Z2963 121),(R Z7645 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 (R u74 Z586 74) 76),Z4446,(R u76 (R u74 Z586 74) 76),(R u76 (R u74 Z586 74) 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5305,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6996 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3351,(R Z7763 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4907 u78 78) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,Z5553,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7283,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3614⟩,⟨⟨Z1090,(R Z5027 u78 78),Z1090,Z1090⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5759 u106 106),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u56 Z2679 56),Z7473,(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1145 7),(R Z5068 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),Z5817,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7526 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4218,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1421 90),Z5222,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2248,(R Z6842 u28 28),Z2248,Z2248⟩,⟨(R u121 Z3059 121),Z7705,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z673 u10 10),(R Z4554 u106 106),(R Z673 u10 10),(R Z673 u10 10)⟩,⟨(R u1 Z1674 1),Z5448,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2448 u127 127),Z7199,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3427,Z7804,Z3427,Z3427⟩⟩,⟨⟨Z935,(R Z4935 u78 78),Z935,Z935⟩,⟨Z1838,(R Z5609 u106 106),Z1838,Z1838⟩,⟨(R (R Z2612 u118 118) u122 122),Z7348,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u56 Z1189 56),(R Z5109 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2083,(R Z6409 u28 28),Z2083,Z2083⟩,⟨(R u56 Z2881 56),Z7587,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4342,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1484,Z5245,Z1484,Z1484⟩,⟨(R u76 Z2288 76),Z6866,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R Z3120 u122 122),Z7732,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z740 71),Z4602,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1735 u38 38),Z5489,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2478 u64 64),Z7245,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3475,Z7831,Z3475,Z3475⟩⟩,⟨⟨Z977,(R Z4973 u78 78),Z977,Z977⟩,⟨Z1863,Z5636,Z1863,Z1863⟩,⟨Z2646,Z7412,Z2646,Z2646⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4092 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5133 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z6760,Z2194,Z2194⟩,⟨(R u57 Z2939 57),Z7614,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z526 76),Z4422,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1582,Z5279,Z1582,Z1582⟩,⟨(R Z2345 u125 125),Z6931,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3306 126),(R Z7749 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z801 76),Z4666,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1793,Z5525,Z1793,Z1793⟩,⟨Z2501,(R Z7263 u31 31),Z2501,Z2501⟩,Z3534⟩,⟨⟨(R u117 Z1056 117),(R Z4997 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),Z5681,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2665,(R Z7450 u28 28),Z2665,Z2665⟩,Z3775⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4151 u84 84) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5170 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2228,(R Z6808 u28 28),Z2228,Z2228⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7660,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z592 76),Z4461,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1637,Z5423,Z1637,Z1637⟩,⟨(R u63 Z2407 63),Z7017,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3357,(R Z7767 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4912 u78 78) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,Z5560,Z1822,Z1822⟩,⟨(R u121 Z2547 121),Z7288,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3618⟩,⟨⟨Z1100,(R Z5034 u78 78),Z1100,Z1100⟩,⟨(R u7 Z1987 7),(R Z5766 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2684 56),Z7482,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1163 71),(R Z5090 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2038 56),Z5826,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7547,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4227,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1427,Z5227,Z1427,Z1427⟩,⟨Z2256,(R Z6846 u28 28),Z2256,Z2256⟩,⟨(R Z3092 u64 64),Z7712,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z677 u10 10),(R Z4567 u106 106),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u65 Z1694 65),(R Z5466 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2452 u127 127),Z7208,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3446,Z7812,Z3446,Z3446⟩⟩,⟨⟨Z943,(R (R Z4956 u78 78) u106 106),Z943,Z943⟩,⟨Z1848,(R Z5615 u106 106),Z1848,Z1848⟩,⟨Z2620,(R Z7355 u28 28),Z2620,Z2620⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4052 u78 78) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u56 Z1197 56),(R (R Z5117 u84 84) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2121 121),(R Z6497 u31 31),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u56 Z2888 56),(R Z7591 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4362,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5251,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2316 u61 61),Z6875,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u62 Z3191 62),(R (R Z7736 u28 28) u31 31),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z748 71),Z4615,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1744 102),Z5501,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2482,(R Z7249 u28 28),Z2482,Z2482⟩,⟨Z3500,Z7836,Z3500,Z3500⟩⟩,⟨⟨Z986,(R (R Z4981 u78 78) u106 106),Z986,Z986⟩,⟨Z1867,(R Z5663 u106 106),Z1867,Z1867⟩,⟨Z2651,Z7422,Z2651,Z2651⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4102 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5150 u84 84) u106 106),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2204,Z6786,Z2204,Z2204⟩,⟨(R u57 Z2946 57),Z7626,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 (R u74 Z574 74) 76),(R Z4431 u106 106),(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,⟨Z1591,Z5286,Z1591,Z1591⟩,⟨(R u62 Z2351 62),(R Z6961 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3319,(R Z7753 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z808 u78 78),Z4686,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1802,(R Z5542 u106 106),Z1802,Z1802⟩,⟨Z2505,Z7268,Z2505,Z2505⟩,Z3575⟩,⟨⟨(R u117 Z1067 117),(R (R Z5014 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z1955 102),Z5688,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2670,(R Z7457 u31 31),Z2670,Z2670⟩,Z3782⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4163 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1373,(R Z5178 u84 84),Z1373,Z1373⟩,⟨Z2234,Z6816,Z2234,Z2234⟩,⟨(R u57 Z3021 57),Z7676,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z605,Z4477,Z605,Z605⟩,⟨Z1651,Z5429,Z1651,Z1651⟩,⟨(R u63 Z2413 63),Z7031,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3375,(R Z7779 u31 31),Z3375,Z3375⟩⟩,⟨⟨Z877,(R (R Z4916 u78 78) u84 84),Z877,Z877⟩,⟨Z1826,Z5567,Z1826,Z1826⟩,⟨Z2560,Z7296,Z2560,Z2560⟩,Z3633⟩,⟨⟨Z1105,(R Z5042 u78 78),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z5774 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2695,Z7490,Z2695,Z2695⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5060 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2012 71),Z5794,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7512 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4182 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1385,(R Z5212 u106 106),Z1385,Z1385⟩,⟨Z2240,Z6834,Z2240,Z2240⟩,⟨(R u57 Z3032 57),(R Z7692 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z647 u73 73) u78 78),Z4490,(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,⟨(R Z1656 u94 94),Z5437,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2423,Z7183,Z2423,Z2423⟩,⟨Z3385,(R Z7791 u31 31),Z3385,Z3385⟩⟩,⟨⟨(R u90 Z899 90),(R Z4925 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1831,Z5589,Z1831,Z1831⟩,⟨Z2589,(R Z7322 u28 28),Z2589,Z2589⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1172 71),(R Z5100 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z2058 102),Z5855,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7578 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4247,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u76 Z1439 76),Z5235,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2275 76),Z6858,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3103,Z7717,Z3103,Z3103⟩⟩,⟨⟨(R u7 Z714 7),(R Z4584 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z5475,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,Z7223,Z2459,Z2459⟩,⟨Z3455,Z7823,Z3455,Z3455⟩⟩,⟨⟨(R Z966 u84 84),(R Z4964 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1854,Z5623,Z1854,Z1854⟩,⟨Z2637,(R Z7360 u28 28),Z2637,Z2637⟩,Z3712⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4067 u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1210,(R Z5122 u84 84),Z1210,Z1210⟩,⟨Z2157,(R Z6565 u28 28),Z2157,Z2157⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7596 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z506,Z4391,Z506,Z506⟩,⟨(R u62 Z1509 62),(R Z5269 u106 106),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2325,Z6880,Z2325,Z2325⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R Z7741 u28 28),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z772,Z4642,Z772,Z772⟩,⟨Z1773,Z5514,Z1773,Z1773⟩,⟨Z2489,(R Z7254 u28 28),Z2489,Z2489⟩,⟨Z3512,Z7845,Z3512,Z3512⟩⟩,⟨⟨Z1023,(R Z4986 u78 78),Z1023,Z1023⟩,⟨(R Z1897 u53 53),(R Z5670 u106 106),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2658,Z7443,Z2658,Z2658⟩,Z3753⟩⟩,⟨⟨⟨Z268,(R Z4116 u78 78),Z268,Z268⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5158 u84 84),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2215,(R Z6796 u28 28),Z2215,Z2215⟩,⟨(R u121 Z2957 121),(R Z7633 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 (R u74 Z583 74) 76),Z4439,(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,⟨(R Z1605 u127 127),Z5296,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2367 62),(R (R Z6992 u28 28) u31 31),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3337,(R Z7760 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z840 65),Z4704,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,(R Z5549 u106 106),Z1815,Z1815⟩,⟨(R u57 Z2516 57),Z7275,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3595⟩,⟨⟨Z1082,(R Z5022 u78 78),Z1082,Z1082⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z5754 u106 106),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z2675,Z7465,Z2675,Z2675⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1135 7),(R Z5065 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z5802,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2758 117),Z7520,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4206,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1390,Z5216,Z1390,Z1390⟩,⟨Z2244,(R (R Z6839 u28 28) u31 31),Z2244,Z2244⟩,⟨(R u121 Z3047 121),(R Z7696 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z655,Z4496,Z655,Z655⟩,⟨(R u1 Z1666 1),Z5445,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2434,Z7195,Z2434,Z2434⟩,⟨Z3422,Z7799,Z3422,Z3422⟩⟩,⟨⟨Z919,(R Z4930 u78 78),Z919,Z919⟩,⟨Z1835,Z5593,Z1835,Z1835⟩,⟨(R (R Z2608 u118 118) u122 122),Z7339,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3927,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1183,(R Z5106 u84 84),Z1183,Z1183⟩,⟨(R u102 Z2071 102),Z6013,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u117 Z2864 117),Z7584,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4322,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5240,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2285,Z6862,Z2285,Z2285⟩,⟨Z3117,Z7728,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z733 71),Z4596,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1726,Z5483,Z1726,Z1726⟩,⟨Z2472,Z7241,Z2472,Z2472⟩,⟨Z3470,Z7828,Z3470,Z3470⟩⟩,⟨⟨Z973,(R Z4970 u78 78),Z973,Z973⟩,⟨Z1858,Z5630,Z1858,Z1858⟩,⟨Z2643,Z7382,Z2643,Z2643⟩,Z3719⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4086 u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5130 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2162 u10 10),Z6753,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7605,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4399,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1520 62),(R Z5275 u106 106),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2339,Z6913,Z2339,Z2339⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7745 u28 28),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z783 u12 12),Z4651,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1790,(R Z5522 u106 106),Z1790,Z1790⟩,⟨Z2497,(R Z7260 u31 31),Z2497,Z2497⟩,⟨Z3528,Z7851,Z3528,Z3528⟩⟩,⟨⟨Z1051,(R Z4994 u78 78),Z1051,Z1051⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5675,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2662,(R Z7447 u28 28),Z2662,Z2662⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),(R Z4142 u84 84),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1341,(R Z5165 u84 84),Z1341,Z1341⟩,⟨Z2223,Z6802,Z2223,Z2223⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7648 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 (R u74 Z587 74) 76),Z4447,(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5418,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2401,(R Z6997 u28 28),Z2401,Z2401⟩,⟨Z3352,(R Z7764 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4908 u78 78) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,Z5554,Z1819,Z1819⟩,⟨(R u121 Z2541 121),Z7284,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3615⟩,⟨⟨Z1097,(R Z5029 u78 78),Z1097,Z1097⟩,⟨(R u7 Z1981 7),(R Z5761 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2681,Z7478,Z2681,Z2681⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1148 7),(R Z5071 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2024,Z5818,Z2024,Z2024⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7528 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4219,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5223,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2250,(R Z6843 u28 28),Z2250,Z2250⟩,⟨(R u121 Z3060 121),Z7707,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z674 u10 10),(R Z4556 u106 106),(R Z674 u10 10),(R Z674 u10 10)⟩,⟨(R u1 Z1675 1),Z5449,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2449,Z7201,Z2449,Z2449⟩,⟨Z3428,Z7808,Z3428,Z3428⟩⟩,⟨⟨Z938,(R Z4952 u78 78),Z938,Z938⟩,⟨Z1845,(R Z5610 u106 106),Z1845,Z1845⟩,⟨Z2613,Z7349,Z2613,Z2613⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3967,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u56 Z1191 56),(R Z5110 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2086 57),Z6441,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u56 Z2882 56),(R (R Z7588 u28 28) u31 31),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z365 71),Z4343,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1485,(R Z5248 u106 106),Z1485,Z1485⟩,⟨(R Z2289 u106 106),Z6867,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3121 u122 122),(R (R Z7733 u28 28) u31 31),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z742 71),Z4603,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1738 u38 38),Z5492,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2479 u64 64),Z7246,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3489,Z7832,Z3489,Z3489⟩⟩,⟨⟨Z980,(R Z4974 u78 78),Z980,Z980⟩,⟨Z1864,Z5638,Z1864,Z1864⟩,⟨Z2647,(R Z7413 u28 28),Z2647,Z2647⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4094 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1250 57),(R Z5136 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2196,Z6761,Z2196,Z2196⟩,⟨(R u57 Z2940 57),Z7615,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4424,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1584,Z5280,Z1584,Z1584⟩,⟨(R Z2346 u125 125),Z6941,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7750 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z802 76),Z4667,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1794,Z5526,Z1794,Z1794⟩,⟨Z2502,(R Z7264 u31 31),Z2502,Z2502⟩,Z3550⟩,⟨⟨(R u117 Z1058 117),(R Z5000 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1951 102),Z5682,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2666,(R Z7451 u28 28),Z2666,Z2666⟩,Z3776⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4154 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5172 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2230,Z6811,Z2230,Z2230⟩,⟨Z3018,Z7668,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z597 76),Z4462,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1640,Z5424,Z1640,Z1640⟩,⟨Z2408,Z7021,Z2408,Z2408⟩,⟨Z3359,(R Z7768 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4913 u78 78) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,Z5561,Z1823,Z1823⟩,⟨(R u121 Z2548 121),Z7289,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3619⟩,⟨⟨Z1101,(R Z5036 u78 78),Z1101,Z1101⟩,⟨(R u7 Z1990 7),(R Z5768 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 Z2685 56),Z7483,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1165 71),(R Z5094 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2047 56),Z5830,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7548,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4231,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u76 Z1430 76),Z5228,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2259,(R Z6849 u31 31),Z2259,Z2259⟩,⟨(R (R Z3093 u28 28) u64 64),Z7713,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z678 u10 10),(R Z4570 u106 106),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u65 Z1695 65),(R Z5467 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2453 u127 127),Z7211,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3449,Z7813,Z3449,Z3449⟩⟩,⟨⟨Z954,(R Z4957 u78 78),Z954,Z954⟩,⟨Z1849,Z5617,Z1849,Z1849⟩,⟨Z2623,(R Z7356 u28 28),Z2623,Z2623⟩,Z3696⟩⟩,⟨⟨⟨Z141,(R Z4055 u78 78),Z141,Z141⟩,⟨(R u56 Z1200 56),(R Z5118 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2123 121),Z6521,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u56 Z2890 56),(R Z7592 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u71 Z369 71),Z4363,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5252,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2318 u61 61),Z6876,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u62 Z3192 62),(R (R Z7737 u28 28) u31 31),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z749 71),Z4622,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1750 102),Z5509,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2485,(R Z7250 u28 28),Z2485,Z2485⟩,⟨Z3501,Z7839,Z3501,Z3501⟩⟩,⟨⟨Z989,(R Z4982 u78 78),Z989,Z989⟩,⟨Z1868,(R Z5664 u106 106),Z1868,Z1868⟩,⟨Z2652,(R Z7434 u28 28),Z2652,Z2652⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4103 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1274 121),(R (R Z5151 u84 84) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,Z6788,Z2207,Z2207⟩,⟨(R u57 Z2947 57),Z7627,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 (R u74 Z575 74) 76),(R Z4432 u106 106),(R u76 (R u74 Z575 74) 76),(R u76 (R u74 Z575 74) 76)⟩,⟨(R Z1601 u127 127),Z5287,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u62 Z2354 62),(R Z6972 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3324,(R Z7754 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z811,Z4687,Z811,Z811⟩,⟨Z1805,(R Z5543 u106 106),Z1805,Z1805⟩,⟨Z2506,Z7271,Z2506,Z2506⟩,Z3579⟩,⟨⟨Z1070,(R (R Z5015 u78 78) u106 106),Z1070,Z1070⟩,⟨(R u102 Z1957 102),Z5691,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u56 Z2671 56),(R Z7458 u31 31),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3784⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4166 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1376,(R Z5181 u84 84),Z1376,Z1376⟩,⟨Z2236,(R Z6829 u28 28),Z2236,Z2236⟩,⟨(R u57 Z3022 57),Z7678,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z609,Z4478,Z609,Z609⟩,⟨Z1652,Z5431,Z1652,Z1652⟩,⟨(R u63 Z2415 63),Z7032,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3376,(R Z7780 u31 31),Z3376,Z3376⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4919 u78 78) u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1827,Z5570,Z1827,Z1827⟩,⟨Z2576,(R Z7297 u28 28),Z2576,Z2576⟩,Z3635⟩,⟨⟨Z1108,(R Z5045 u78 78),Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R Z5777 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2700,(R Z7491 u28 28),Z2700,Z2700⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36329 ok36329)
