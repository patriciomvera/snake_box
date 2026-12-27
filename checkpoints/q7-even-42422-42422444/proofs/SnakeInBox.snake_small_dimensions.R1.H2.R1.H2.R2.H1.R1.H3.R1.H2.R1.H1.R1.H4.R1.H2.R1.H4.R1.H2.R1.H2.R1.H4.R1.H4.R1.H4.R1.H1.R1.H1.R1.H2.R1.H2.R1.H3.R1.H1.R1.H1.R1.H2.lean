import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s19739 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13422755912) (lf 90117) (lf 90117)) (node (lf 8265006124671624773776) (lf 6272559594774731063308) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 123709085524113) (lf 3350935)) (node (node (lf 614411) (lf 1026915281094344748) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 6493947550754970746902) (lf 3154468903) (lf 3154468903)) (lf 66526426767385) (lf 3506557)) (node (node (lf 10537312403) (lf 963875880890449984) (lf 10537312403) (lf 10537312403)) (node (lf 12953518256) (lf 7453277332776530870314) (lf 12953518256) (lf 12953518256)) (lf 129757741859012) (lf 7896107267041817853976)) (node (node (lf 102814874558611) (lf 981902374564741206) (lf 102814874558611) (lf 102814874558611)) (lf 5973286981) (lf 3514795) (lf 918820093944234012))) (node (node (node (lf 1335431) (lf 123159664394326) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 6272586616372495335436) (lf 11611185315) (lf 11611185315)) (lf 14430134419) (lf 3244369)) (node (node (lf 647185) (lf 918834387058524214) (lf 647185) (lf 647185)) (node (lf 1507476) (lf 7305703369191469744150) (lf 1507476) (lf 1507476)) (lf 6510321749) (lf 13422878792)) (node (node (lf 84023517438318590189256710) (lf 8265096218100487585864) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8338874188302428700867) (lf 7453376415266868084784) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 109412288167125515646877738) (lf 981868289704280088)) (node (node (lf 33537051025429) (lf 1026943867859796064) (lf 33537051025429) (lf 33537051025429)) (lf 114362699776136) (lf 3244303) (lf 85769424027676))) (node (node (node (lf 13221568645) (lf 983146) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 7453376395475658784780) (lf 58827831877675) (lf 58827831877675)) (lf 117112082825364) (lf 3539291)) (node (node (lf 5436088337) (lf 7822284280641524072506) (lf 5436088337) (lf 5436088337)) (node (lf 12953526425) (lf 7674566195271317061658) (lf 12953526425) (lf 12953526425)) (lf 8265136760400524181660) (lf 85772107743256)) (node (node (lf 1253401) (lf 954875278705459276) (lf 1253401) (lf 1253401)) (lf 125908377247941) (lf 7584194641) (lf 123155772080156)) (node (node (lf 2214846487) (lf 828743704423596040) (lf 2214846487) (lf 2214846487)) (lf 100344827939109294114897932) (lf 3277083) (lf 116560447045686))) (node (node (node (lf 1122313) (lf 900814490588217388) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 720657310145576980) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 48934106603545) (lf 3391859)) (node (node (lf 1812127763) (lf 981886981401952314) (lf 1812127763) (lf 1812127763)) (node (lf 4362575901) (lf 792721501253402656) (lf 4362575901) (lf 4362575901)) (lf 15101206689) (lf 7822194189957278826520)) (node (node (lf 101715631349911) (lf 8412679184486756958292) (lf 101715631349911) (lf 101715631349911)) (lf 14430052551) (lf 958549) (lf 837755300651417628)) (node (node (lf 53330676293657) (lf 882806691161735176) (lf 53330676293657) (lf 53330676293657)) (lf 8707854107422429315212) (lf 3457325) (lf 112163071557696)))) (node (node (node (node (lf 155659) (lf 123158993305676) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 7231790286609372577804) (lf 2617548835) (lf 2617548835)) (lf 123159329734800) (lf 3506497)) (node (node (lf 95118293082253) (lf 7379535399074901999670) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446957) (lf 6272613643467817746454) (lf 62126769446957) (lf 62126769446957)) (lf 104576584816600607743361050) (lf 10201653272)) (node (node (lf 117108525703317) (lf 1008911877164236864) (lf 117108525703317) (lf 117108525703317)) (node (lf 1597507) (lf 93464394448938) (lf 1597507) (lf 1597507)) (lf 129757741613220) (lf 900803496411463704)) (node (node (lf 120409073901723) (lf 1026938370301657174) (lf 120409073901723) (lf 120409073901723)) (lf 48933703852041) (lf 3211529) (lf 954848890426392604))) (node (node (node (lf 1597603) (lf 125358956118106) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 693631314334793740) (lf 15369347237) (lf 15369347237)) (lf 1744981) (lf 3391829)) (node (node (lf 81605370723245044590002182) (lf 954863184077553718) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 891795194289569814) (lf 34638307581975) (lf 34638307581975)) (lf 6241820701) (lf 15033491552)) (node (node (lf 87421443301523) (lf 8265105225299742343240) (lf 87421443301523) (lf 87421443301523)) (node (lf 97926681079912863791333380) (lf 936856486981271620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315742797) (lf 1026904285441196056)) (node (node (lf 85837127663780156267462668) (lf 125351842627684) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 119860459299010) (lf 3178773) (lf 105564659515436))) (node (node (node (lf 11074183301) (lf 819749698234925100) (lf 11074183301) (lf 11074183301)) (node (lf 11544125602) (lf 6493929535256949604372) (lf 11544125602) (lf 11544125602)) (lf 48934106488855) (lf 3490145)) (node (node (lf 11879456909) (lf 864793391090106426) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 7453277323980437848090) (lf 34638576050203) (lf 34638576050203)) (lf 1843359) (lf 100065759117336)) (node (node (lf 18143619768329) (lf 981896876469731404) (lf 18143619768329) (lf 18143619768329)) (lf 7822338331541218279556) (lf 1007735) (lf 10469965852)) (node (node (lf 4228112407) (lf 7305586267904576503816) (lf 4228112407) (lf 4228112407)) (lf 130305886871749) (lf 3522845) (lf 12214681654))) (node (node (node (lf 9740205143286557491204) (lf 918828889500385324) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 95119232770189) (lf 792714902438805524) (lf 95119232770189) (lf 95119232770189)) (lf 66526426882121) (lf 3408249)) (node (node (lf 10403111059) (lf 1026922977675739194) (lf 10403111059) (lf 10403111059)) (node (lf 34638576148527) (lf 7453376406470775062560) (lf 34638576148527) (lf 34638576148527)) (lf 7181475939) (lf 7822239225953552613400)) (node (node (lf 101715094446217) (lf 981901274516242516) (lf 101715094446217) (lf 101715094446217)) (lf 44535120453701) (lf 1693419988264583256) (lf 864776897878818844)) (node (node (lf 123705863954589) (lf 891787497708175368) (lf 123705863954589) (lf 123705863954589)) (lf 5302214727) (lf 3309873) (lf 125357211287616)))) (node (node (node (node (lf 548883) (lf 13691191372) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 666609716570521612) (lf 11476967587) (lf 11476967587)) (lf 6107603027) (lf 3162439)) (node (node (lf 112711552835717) (lf 864791191529979958) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751766673) (lf 7305631311597431685142) (lf 106114751766673) (lf 106114751766673)) (lf 14698504347) (lf 1008889888475185176)) (node (node (lf 10537312389) (lf 105560633327680) (lf 10537312389) (lf 10537312389)) (node (lf 13624713411) (lf 891806190613872682) (lf 13624713411) (lf 13624713411)) (lf 1630375) (lf 8412670144302153367576)) (node (node (lf 981886983952629915) (lf 1008926171352268890) (lf 981886983952629915) (lf 981886983952629915)) (lf 110514274869385) (lf 3326217) (lf 8265123215508996046876))) (node (node (node (lf 4630585349) (lf 125359358771296) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199971) (lf 738667310608580620) (lf 30239724199971) (lf 30239724199971)) (lf 102762974726248130400632852) (lf 3359063)) (node (node (lf 10604380294) (lf 981884782378696758) (lf 10604380294) (lf 10604380294)) (node (lf 101717107859607) (lf 7305793441184017317910) (lf 101717107859607) (lf 101717107859607)) (lf 14832853197) (lf 954873081225707592)) (node (node (lf 100615985488019) (lf 1008916274808094792) (lf 100615985488019) (lf 100615985488019)) (node (lf 117111747289283) (lf 111056580591678) (lf 117111747289283) (lf 117111747289283)) (lf 7584194605) (lf 83570937692184)) (node (node (lf 121506840682637) (lf 909809595953266710) (lf 121506840682637) (lf 121506840682637)) (lf 14631395522) (lf 3211543) (lf 125355869110316))) (node (node (node (lf 73735) (lf 837764096207568940) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 7674521155976508391444) (lf 1417261) (lf 1417261)) (lf 14430134471) (lf 3457381)) (node (node (lf 14026940553) (lf 900822188109135930) (lf 14026940553) (lf 14026940553)) (node (lf 1532074) (lf 909811793030365210) (lf 1532074) (lf 1532074)) (lf 123159933796510) (lf 116558433779736)) (node (node (lf 48930482233365) (lf 1008918474770874444) (lf 48930482233365) (lf 48930482233365)) (lf 8412670172896167501956) (lf 1007699) (lf 774704905331245084)) (node (node (lf 10671579287) (lf 7305631303900850290696) (lf 10671579287) (lf 10671579287)) (lf 121510062301325) (lf 3195173) (lf 109963645616186))) (node (node (node (lf 684626317392527492) (lf 954857687056285740) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 792728653582860428) (lf 7453376399873705295892) (lf 792728653582860428) (lf 792728653582860428)) (lf 66526963769429) (lf 3539321)) (node (node (lf 1220629) (lf 7822320312737077985344) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 909815091565248544) (lf 1581121) (lf 1581121)) (lf 1859779) (lf 819738703118647320)) (node (node (lf 828746454143238280) (lf 1008922872280514644) (lf 828746454143238280) (lf 828746454143238280)) (lf 5436416071) (lf 958525) (lf 8043681221830785957916)) (node (node (lf 106113677893777) (lf 891787498916200456) (lf 106113677893777) (lf 106113677893777)) (lf 62128917192781) (lf 3522871) (lf 112163608428616)))) (node (node (node (node (lf 1204357) (lf 14227947604) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 7305586270103599759372) (lf 15235113123) (lf 15235113123)) (lf 14295916739) (lf 3342663)) (node (node (lf 918828891648401540) (lf 8265042165009354391606) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12886352016) (lf 747680007421476886) (lf 12886352016) (lf 12886352016)) (lf 6510321755) (lf 12214919222)) (node (node (lf 7822122132367603810436) (lf 8265060189303468556360) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 14161600707) (lf 891809487940730928) (lf 14161600707) (lf 14161600707)) (lf 8121000009) (lf 8265105198911463276568)) (node (node (lf 18143888236565) (lf 119854284488794) (lf 18143888236565) (lf 18143888236565)) (lf 936859236700815496) (lf 3260685) (lf 1008892085954936860))) (node (node (node (lf 4630814725) (lf 15301689444) (lf 4630814725) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 792710506137124876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 117112149942421) (lf 3391835)) (node (node (lf 2214731785) (lf 100063075188790) (lf 2214731785) (lf 2214731785)) (node (lf 12282282134) (lf 7674755344256643710998) (lf 12282282134) (lf 12282282134)) (lf 15101304989) (lf 116557293224020)) (node (node (lf 7895918115861830975622) (lf 109959216709704) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 125907840344261) (lf 936856480538820676) (lf 125907840344261) (lf 125907840344261)) (lf 15906676941) (lf 109961632350236)) (node (node (lf 990878240020267148) (lf 96764875489328) (lf 990878240020267148) (lf 990878240020267148)) (lf 42336231399437) (lf 3326231) (lf 102266795671606))) (node (node (node (lf 1122439) (lf 864785693971841068) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 693635712381304852) (lf 26941055082509) (lf 26941055082509)) (lf 118211594469526) (lf 3285391)) (node (node (lf 7674638256168252833928) (lf 954865383637680186) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4362575931) (lf 828755800662294560) (lf 4362575931) (lf 4362575931)) (lf 1585320401323098144) (lf 125354526933016)) (node (node (lf 88520954929301) (lf 112157703094348) (lf 88520954929301) (lf 88520954929301)) (lf 12027628456416746422278) (lf 1859795) (lf 7084387479601361141788)) (node (node (lf 53328528793625) (lf 7305658325498614562824) (lf 53328528793625) (lf 53328528793625)) (lf 8707854109071898132676) (lf 3309863) (lf 12483117114))) (node (node (node (lf 900803498022609030) (lf 1008900882047959084) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1062946280693858444) (lf 909808494495481876) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 66526426865689) (lf 3391869)) (node (node (lf 10182728842672787832836) (lf 7896161332227578953792) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11806208975238779502624) (lf 7674737337554715590692) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 107598678076771388835266596) (lf 7896071238244798824472)) (node (node (lf 50031738724379) (lf 116555749605460) (lf 50031738724379) (lf 50031738724379)) (lf 4899528713) (lf 1941725) (lf 7822338307344378200092)) (node (node (lf 123708011454617) (lf 5682263784414951669772) (lf 123708011454617) (lf 123708011454617)) (lf 101553901350691461164236816) (lf 3473723) (lf 123158724870216))))) (node (node (node (node (node (lf 155653) (lf 116561923440716) (lf 155653) (lf 155653)) (node (lf 8265006124671624741008) (lf 6493920523659648335884) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 123159329734856) (lf 3375425)) (node (node (lf 42334217805837) (lf 94565517049900) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 693636810148102166) (lf 4228243499) (lf 4228243499)) (lf 1794139) (lf 3539325)) (node (node (lf 117108525670547) (lf 963875881427320896) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953518240) (lf 792726998811541546) (lf 12953518240) (lf 12953518240)) (lf 129757741858980) (lf 8043681219631762702360)) (node (node (lf 120407060603027) (lf 1008923971792142422) (lf 120407060603027) (lf 120407060603027)) (lf 48933166948361) (lf 3547567) (lf 8043735265026314502172))) (node (node (node (lf 1597575) (lf 125358687682646) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 6493947545257412608012) (lf 125905692565667) (lf 125905692565667)) (lf 14698569923) (lf 3293521)) (node (node (lf 385055) (lf 918834387595395126) (lf 385055) (lf 385055)) (node (lf 1343636) (lf 7674638250666331865110) (lf 1343636) (lf 1343636)) (lf 6510321741) (lf 14228185172)) (node (node (lf 84023517546404981246148614) (lf 954873079279550536) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1613893) (lf 7674737344151785357360) (lf 1613893) (lf 1613893)) (lf 1941613) (lf 1008889886931681304)) (node (node (lf 18143888187405) (lf 1026943868396666976) (lf 18143888187405) (lf 18143888187405)) (lf 1663051) (lf 3260687) (lf 85769960947740))) (node (node (node (lf 10000375941) (lf 983152) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 7674737324360576057356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 990909030104334484) (lf 3318163)) (node (node (lf 5436219409) (lf 7896071256936496496698) (lf 5436219409) (lf 5436219409)) (node (lf 105565532897432) (lf 720660608680460314) (lf 105565532897432) (lf 105565532897432)) (lf 15101288663) (lf 7895909108658213191704)) (node (node (lf 18143619768341) (lf 954875279242330188) (lf 18143619768341) (lf 18143619768341)) (lf 125907840311429) (lf 7584194609) (lf 125354795368476)) (node (node (lf 4228128799) (lf 7305577260705321746440) (lf 4228128799) (lf 4228128799)) (lf 114912724082885) (lf 3293467) (lf 117659958689846))) (node (node (node (lf 9739988966106397196292) (lf 900814490990870572) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292645) (lf 747678907909849108) (lf 97318390292645) (lf 97318390292645)) (lf 53332287348809) (lf 3506547)) (node (node (lf 10134659219) (lf 1008908578629353530) (lf 10134659219) (lf 10134659219)) (node (lf 4094009373) (lf 101165807894560) (lf 4094009373) (lf 4094009373)) (lf 123709890896033) (lf 7895981166252251250712)) (node (node (lf 101715094462601) (lf 963886876006727764) (lf 101715094462601) (lf 101715094462601)) (lf 14430036163) (lf 8121147479) (lf 7379562406379015110684)) (node (node (lf 87045020344130017658339344) (lf 891813890416492552) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 8707854109071898083468) (lf 3522861) (lf 116561118134336)))) (node (node (node (node (lf 286731) (lf 125358016593996) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 7305577262904345001996) (lf 2885984291) (lf 2885984291)) (lf 123159329702032) (lf 3522881)) (node (node (lf 112710479126669) (lf 837769593363054646) (lf 112710479126669) (lf 112710479126669)) (node (lf 11215908654132681342992) (lf 6493974572352735019030) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14832853147) (lf 918817895927611416)) (node (node (lf 10268876933) (lf 1008911877701107776) (lf 10268876933) (lf 10268876933)) (node (lf 4765294659) (lf 882798991359115306) (lf 4765294659) (lf 4765294659)) (lf 1859783) (lf 918817894920978456)) (node (node (lf 120409073868947) (lf 1026938370838528086) (lf 120409073868947) (lf 120409073868947)) (lf 5436416009) (lf 3227913) (lf 954848890963263516))) (node (node (node (lf 873787397950718084) (lf 14630600794) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369281669) (lf 720652910354235404) (lf 15369281669) (lf 15369281669)) (lf 46734814781461) (lf 3424597)) (node (node (lf 1187975) (lf 954863184614424630) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 909809593067487254) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6241755165) (lf 15301927012)) (node (node (lf 118207768879251) (lf 963880279473832008) (lf 118207768879251) (lf 118207768879251)) (node (lf 112713432342723) (lf 936857586492899398) (lf 112713432342723) (lf 112713432342723)) (lf 7315742765) (lf 1026904285978066968)) (node (node (lf 88521223397525) (lf 125352379498596) (lf 88521223397525) (lf 88521223397525)) (lf 13691871426) (lf 3195157) (lf 109962706092076))) (node (node (node (lf 13221666949) (lf 7084387488397454164012) (lf 13221666949) (lf 13221666949)) (node (lf 12483657899) (lf 828744804740546580) (lf 12483657899) (lf 12483657899)) (lf 12618104419557713788950) (lf 3514795)) (node (node (lf 14026940557) (lf 7822320309438543102010) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124558541550665770) (lf 84668301426714) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1794263) (lf 102264782405656)) (node (node (lf 48930482233367) (lf 981896877006602316) (lf 48930482233367) (lf 48930482233367)) (lf 8412634141899923931268) (lf 974947) (lf 6862963500321660567580)) (node (node (lf 10805829787) (lf 675614716802023432) (lf 10805829787) (lf 10805829787)) (lf 121510062301381) (lf 3178785) (lf 12214730806))) (node (node (node (lf 9740205143287027277830) (lf 918828890037256236) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130303739125925) (lf 936849887495585812) (lf 130303739125925) (lf 130303739125925)) (lf 48934106505241) (lf 3424633)) (node (node (lf 14161207443) (lf 102262098444346) (lf 14161207443) (lf 14161207443)) (node (lf 96111964126363120197550110) (lf 7674737335355692335136) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1876195) (lf 7896026202248525037592)) (node (node (lf 101715631349897) (lf 981901275053113428) (lf 101715631349897) (lf 101715631349897)) (lf 4899528773) (lf 1007723) (lf 864776898415689756)) (node (node (lf 88521223381137) (lf 7305793433487435923464) (lf 88521223381137) (lf 88521223381137)) (lf 1712209) (lf 3326257) (lf 12885770304)))) (node (node (node (node (lf 548899) (lf 117661971955796) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 5903633720499123699724) (lf 15235063971) (lf 15235063971)) (lf 6107619411) (lf 3227975)) (node (node (lf 112711552966797) (lf 7527172402059630149686) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995944592) (lf 7674566193072293806102) (lf 105564995944592) (lf 105564995944592)) (lf 120410684874907) (lf 83571944390680)) (node (node (lf 117108525670533) (lf 105561170247744) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161584323) (lf 909820589123387434) (lf 14161584323) (lf 14161584323)) (lf 15168225446) (lf 954846691403137048)) (node (node (lf 981886983818403986) (lf 1026940568922259546) (lf 981886983818403986) (lf 981886983818403986)) (lf 114912455614601) (lf 3178765) (lf 981870488190664732))) (node (node (node (lf 1409392645) (lf 15033253984) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 6494019602851450667020) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 102762974708232082422267924) (lf 3408215)) (node (node (lf 1187857) (lf 1008906379606097974) (lf 1187857) (lf 1187857)) (node (lf 12349530278) (lf 7453367393773962166294) (lf 12349530278) (lf 12349530278)) (lf 14832853149) (lf 112159246712908)) (node (node (lf 118209782145171) (lf 1008916275210747976) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907840311491) (lf 114355115524158) (lf 125907840311491) (lf 125907840311491)) (lf 7315693645) (lf 94568469331996)) (node (node (lf 720662262378037388) (lf 82471224541206) (lf 720662262378037388) (lf 720662262378037388)) (lf 1679437) (lf 3227927) (lf 11543593004))) (node (node (node (lf 188423) (lf 837764096744439852) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 675621313871790100) (lf 26941055131685) (lf 26941055131685)) (lf 14430134423) (lf 3506533)) (node (node (lf 11879587985) (lf 918836586618650682) (lf 11879587985) (lf 11879587985)) (node (lf 1532058) (lf 738678305724858400) (lf 1532058) (lf 1532058)) (lf 1843297) (lf 117657945423896)) (node (node (lf 48929945329673) (lf 1026932872340865100) (lf 48929945329673) (lf 48929945329673)) (lf 1630279) (lf 811091) (lf 774704905868115996)) (node (node (lf 1302683) (lf 720650713075810312) (lf 1302683) (lf 1302683)) (lf 130306155323533) (lf 3162407) (lf 116560715481146))) (node (node (node (lf 7379382255801213173892) (lf 963864885774172204) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062946280693907620) (lf 7674737328758622568468) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 53332287332377) (lf 3187075)) (node (node (lf 46731190509587) (lf 8265042170506912530496) (lf 46731190509587) (lf 46731190509587)) (node (lf 35738356162593) (lf 936836689329520672) (lf 35738356162593) (lf 35738356162593)) (lf 1859747) (lf 7379535382582227583000)) (node (node (lf 828750302635278472) (lf 1008922872817385556) (lf 828750302635278472) (lf 828750302635278472)) (lf 44535120453641) (lf 893021) (lf 8265042150715703230492)) (node (node (lf 123705863938193) (lf 909801897425715208) (lf 123705863938193) (lf 123705863938193)) (lf 101553310987325458780586000) (lf 3359035) (lf 116561655005256)))) (node (node (node (node (lf 1335429) (lf 14227996756) (lf 1335429) (lf 1335429)) (node (lf 1017906985415508131) (lf 7453160222693544607756) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 14295916691) (lf 3457357)) (node (node (lf 918828892453707908) (lf 900819988146356278) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3959873587) (lf 6494019608349008805910) (lf 3959873587) (lf 3959873587)) (lf 6241869909) (lf 12214255627)) (node (node (lf 1237015) (lf 918844282663174216) (lf 1237015) (lf 1237015)) (node (lf 15235342531) (lf 96762929332272) (lf 15235342531) (lf 15235342531)) (lf 8121098313) (lf 8412679151501408124952)) (node (node (lf 18143888236557) (lf 119854821359706) (lf 18143888236557) (lf 18143888236557)) (lf 936859236700815496) (lf 3293453) (lf 1008892086491807772))) (node (node (node (lf 9463472261) (lf 15301738596) (lf 9463472261) (lf 9463472261)) (node (lf 12282290339) (lf 891789696731430924) (lf 12282290339) (lf 12282290339)) (lf 121510330671253) (lf 3440987)) (node (node (lf 3288473609) (lf 100063612059702) (lf 3288473609) (lf 3288473609)) (node (lf 12953526455) (lf 909809594007109654) (lf 12953526455) (lf 12953526455)) (lf 14832804045) (lf 117656804786262)) (node (node (lf 7896026202252887867526) (lf 109959216758856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 125908377215173) (lf 909835982286176326) (lf 125908377215173) (lf 125908377215173)) (lf 15906676909) (lf 112160655638556)) (node (node (lf 990879889489035404) (lf 5460866824533992112136) (lf 990879889489035404) (lf 990879889489035404)) (lf 44535388872717) (lf 3490073) (lf 105565330604086))) (node (node (node (lf 1237127) (lf 864785694508711980) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 720657308400746516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 53332287348821) (lf 3408241)) (node (node (lf 1204243) (lf 963872582355566650) (lf 1204243) (lf 1204243)) (node (lf 4094124077) (lf 7674611234566125731872) (lf 4094124077) (lf 4094124077)) (lf 12986944727638820388896) (lf 10201415704)) (node (node (lf 84122774184073) (lf 112158239965260) (lf 84122774184073) (lf 84122774184073)) (lf 12027664485213765386246) (lf 1851602) (lf 7822257242551085383708)) (node (node (lf 35736342732825) (lf 747672310840082440) (lf 35736342732825) (lf 35736342732825)) (lf 8117504253868195217548) (lf 3326247) (lf 12483166266))) (node (node (node (lf 106507) (lf 1008900882584829996) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 936830092259754004) (lf 3288719403) (lf 3288719403)) (lf 66526963769417) (lf 3416479)) (node (node (lf 83418980732527781374738436) (lf 8265096213702441074752) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1441187618913386528) (lf 7674737338654227218470) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 130307497681093) (lf 864774698855563288)) (node (node (lf 85231410240267290920763402) (lf 116556286476372) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 48933703852101) (lf 1933532) (lf 8265060165114212745244)) (node (node (lf 123708011454609) (lf 5903624713299868942348) (lf 123708011454609) (lf 123708011454609)) (lf 123709085556937) (lf 3506491) (lf 125357748158536))))) (node (node (node (node (node (lf 286725) (lf 117661435084876) (lf 286725) (lf 286725)) (node (lf 8265006124671490523280) (lf 828743704692031500) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1008921229187940496) (lf 3408193)) (node (node (lf 80999653353768227677749252) (lf 94566053920812) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 7453178242589612261398) (lf 4228243495) (lf 4228243495)) (lf 12765696388745191374922) (lf 3383707)) (node (node (lf 14295408787) (lf 981890279399964736) (lf 14295408787) (lf 14295408787)) (node (lf 12953452704) (lf 101166478770218) (lf 12953452704) (lf 12953452704)) (lf 125909249589412) (lf 8265042148516679974936)) (node (node (lf 120409073885339) (lf 1008923972329013334) (lf 120409073885339) (lf 120409073885339)) (lf 4899512329) (lf 3383707) (lf 8265096193911231774748))) (node (node (node (lf 1335443) (lf 14362214486) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 693631312589963276) (lf 15369281699) (lf 15369281699)) (lf 14698569875) (lf 3342673)) (node (node (lf 647199) (lf 7896161326730020814902) (lf 647199) (lf 647199)) (node (lf 12349374612) (lf 792716003695263766) (lf 12349374612) (lf 12349374612)) (lf 6510321693) (lf 14362402902)) (node (node (lf 84023517546408279848181766) (lf 954873080219074632) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 46734412161093) (lf 891809489148756016) (lf 46734412161093) (lf 46734412161093)) (lf 7584194667) (lf 1008889887468552216)) (node (node (lf 33537319477269) (lf 123152819372128) (lf 33537319477269) (lf 33537319477269)) (lf 58829979623499) (lf 3293455) (lf 100067101294636))) (node (node (node (lf 11074117765) (lf 7379517379178834346028) (lf 11074117765) (lf 11074117765)) (node (lf 102815948431523) (lf 936825694213242892) (lf 102815948431523) (lf 102815948431523)) (lf 120960574849172) (lf 3408225)) (node (node (lf 9731940489) (lf 8412580091001303466042) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 6494019610548032061466) (lf 1531963) (lf 1531963)) (lf 1843419) (lf 702645112806801432)) (node (node (lf 13745439023113) (lf 963882477960216652) (lf 13745439023113) (lf 13745439023113)) (lf 125908377182341) (lf 7583965233) (lf 10469851164)) (node (node (lf 2080595991) (lf 666607517547266056) (lf 2080595991) (lf 2080595991)) (lf 114912724082829) (lf 3440925) (lf 123157516910646))) (node (node (node (lf 79791760533807327459983364) (lf 900814491527741484) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 6494019607249497178132) (lf 97318390292621) (lf 97318390292621)) (lf 66526963769431) (lf 3252619)) (node (node (lf 10403094675) (lf 1008908579166224442) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 936836688792502304) (lf 35738356244535) (lf 35738356244535)) (lf 123709823778976) (lf 8264916047727113371672)) (node (node (lf 88520954912905) (lf 963886876543598676) (lf 88520954912905) (lf 88520954912905)) (lf 963880284776317062) (lf 8121147447) (lf 7822284264148849655836)) (node (node (lf 87046200935750735069642768) (lf 936849886690279432) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 5436465227) (lf 3178801) (lf 117660629778496)))) (node (node (node (node (lf 548875) (lf 13691076684) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 7453151215494289850380) (lf 2886000675) (lf 2886000675)) (lf 1728595) (lf 3547567)) (node (node (lf 112711552868493) (lf 837769593765707830) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124826914795126800) (lf 828750302432985110) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14698569931) (lf 954846692946640920)) (node (node (lf 117108257235077) (lf 1026926275673751616) (lf 117108257235077) (lf 117108257235077)) (node (lf 5033746499) (lf 7453376411968333201450) (lf 5033746499) (lf 5033746499)) (lf 1859751) (lf 7896161310237346398232)) (node (node (lf 837756402579759250) (lf 117655261233238) (lf 837756402579759250) (lf 837756402579759250)) (lf 5973286921) (lf 3260681) (lf 963856089681149980))) (node (node (node (lf 1409359877) (lf 14630649946) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 7674566187574735667212) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 48933972254741) (lf 3473749)) (node (node (lf 1302673) (lf 963870383332311094) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 936831191234363414) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101305051) (lf 1106032)) (node (node (lf 100615985504407) (lf 981894677446475848) (lf 100615985504407) (lf 100615985504407)) (node (lf 117111478853827) (lf 114361558040656) (lf 117111478853827) (lf 117111478853827)) (lf 7584194661) (lf 83570400772120)) (node (node (lf 88521223397517) (lf 125352379547748) (lf 88521223397517) (lf 88521223397517)) (lf 14631403723) (lf 3227925) (lf 116559775957036))) (node (node (node (lf 13221798021) (lf 7379535393577343860780) (lf 13221798021) (lf 13221798021)) (node (lf 102266125508770) (lf 675621312126959636) (lf 102266125508770) (lf 102266125508770)) (lf 103367511405016791359471638) (lf 3391845)) (node (node (lf 10805715081) (lf 8265042167208377647162) (lf 10805715081) (lf 10805715081)) (node (lf 94905178124558541550665754) (lf 7453376403172240179226) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1794207) (lf 105563317338136)) (node (node (lf 48929945346057) (lf 8412724216084984234060) (lf 48929945346057) (lf 48929945346057)) (lf 8412670170696942895236) (lf 974931) (lf 7084324429206577840156)) (node (node (lf 10805829783) (lf 7305604282303086018568) (lf 10805829783) (lf 10805829783)) (lf 130306155323589) (lf 3211553) (lf 12214796342))) (node (node (node (lf 110511187370117) (lf 7896161321232462676012) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390243469) (lf 101165002588180) (lf 97318390243469) (lf 97318390243469)) (lf 66526426882073) (lf 3449251)) (node (node (lf 14161240211) (lf 102262635315258) (lf 14161240211) (lf 14161240211)) (node (lf 11732417495893667069982) (lf 891800693055733792) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15369789635) (lf 8264961083723387158552)) (node (node (lf 720660063086346376) (lf 8412724220483030745172) (lf 720660063086346376) (lf 720660063086346376)) (lf 40136939708425) (lf 1007707) (lf 7527172387765978988572)) (node (node (lf 106113677893785) (lf 882780299661443080) (lf 106113677893785) (lf 106113677893785)) (lf 53331750395977) (lf 3359031) (lf 12885819456)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123159530176596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 6493929530858903093260) (lf 11476983971) (lf 11476983971)) (lf 14430150867) (lf 3260743)) (node (node (lf 774704907479523460) (lf 7822320307239519846454) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12886352044) (lf 720658409657204758) (lf 12886352044) (lf 12886352044)) (lf 990912328639266970) (lf 10470088732)) (node (node (lf 14295474325) (lf 7822338331533634011208) (lf 14295474325) (lf 14295474325)) (node (lf 15235326147) (lf 936842186887659562) (lf 15235326147) (lf 15235326147)) (lf 8121098341) (lf 954846691940007960)) (node (node (lf 981886983952621714) (lf 1026940569324912730) (lf 981886983952621714) (lf 981886983952621714)) (lf 114912455598217) (lf 3195149) (lf 981870488727535644))) (node (node (node (lf 2483200005) (lf 15033303136) (lf 2483200005) (lf 2483200005)) (node (lf 1324083581831888902) (lf 765688908372852748) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 102762974726246480931749908) (lf 3424599)) (node (node (lf 2214731789) (lf 1008906380142968886) (lf 2214731789) (lf 2214731789)) (node (lf 12349530262) (lf 7674728322658879438870) (lf 12349530262) (lf 12349530262)) (lf 15101305045) (lf 963886877550231636)) (node (node (lf 118209782210711) (lf 1008916275747618888) (lf 118209782210711) (lf 118209782210711)) (node (lf 125908377182403) (lf 7674737355146901635140) (lf 125908377182403) (lf 125908377182403)) (lf 7315693613) (lf 102265050841116)) (node (node (lf 990879889489084564) (lf 82471627194390) (lf 990879889489084564) (lf 990879889489084564)) (lf 44535388921925) (lf 3277079) (lf 11543642156))) (node (node (node (lf 319495) (lf 7379562415175108132908) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 693635710636474388) (lf 26941055131661) (lf 26941055131661)) (lf 118211661586583) (lf 3359083)) (node (node (lf 14027071633) (lf 8265096210403906191418) (lf 14027071633) (lf 14027071633)) (node (lf 12550750362) (lf 747685504979615776) (lf 12550750362) (lf 12550750362)) (lf 53332287299617) (lf 119856968712216)) (node (node (lf 48930482233353) (lf 1026932872743518284) (lf 48930482233353) (lf 48930482233353)) (lf 47834058006599) (lf 811059) (lf 7379517370382741323804)) (node (node (lf 1302679) (lf 6272631650169745866760) (lf 1302679) (lf 1302679)) (lf 121509793800333) (lf 3227943) (lf 117660227125306))) (node (node (node (lf 900799099506311300) (lf 963864886311043116) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693907596) (lf 891794095985967124) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 66526426865737) (lf 3219847)) (node (node (lf 46731190542357) (lf 900825486644019264) (lf 46731190542357) (lf 46731190542357)) (node (lf 1441187619047702576) (lf 765702102512386084) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7315693637) (lf 837753101628162072)) (node (node (lf 828750302635262088) (lf 1026937270790029396) (lf 828750302635262088) (lf 828750302635262088)) (lf 5973286983) (lf 761917) (lf 900805694897848348)) (node (node (lf 123708011454621) (lf 936823495189987336) (lf 123708011454621) (lf 123708011454621)) (lf 101553901283135817486237712) (lf 3391803) (lf 117661166649416)))) (node (node (node (node (lf 1597573) (lf 14228062292) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 7674521151578461880332) (lf 1351717) (lf 1351717)) (lf 14698602707) (lf 3490125)) (node (node (lf 253969) (lf 900819988549009462) (lf 253969) (lf 253969)) (node (lf 12416491669) (lf 7453250300183650320406) (lf 12416491669) (lf 12416491669)) (lf 6241869901) (lf 12483354682)) (node (node (lf 47832447000599) (lf 918844283200045128) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161633475) (lf 7305793455477668479024) (lf 14161633475) (lf 14161633475)) (lf 13355992207901063921706) (lf 963853890657894424)) (node (node (lf 33537319477275) (lf 119854821408858) (lf 33537319477275) (lf 33537319477275)) (lf 110514207752328) (lf 3162383) (lf 1026906484464451612))) (node (node (node (lf 10000343173) (lf 15301804132) (lf 10000343173) (lf 10000343173)) (node (lf 100066766635142) (lf 76971720032268) (lf 100066766635142) (lf 100066766635142)) (lf 120960574963908) (lf 3473755)) (node (node (lf 5435957257) (lf 100063612108854) (lf 5435957257) (lf 5435957257)) (node (lf 12416639129) (lf 936831191771381782) (lf 12416639129) (lf 12416639129)) (lf 14832803997) (lf 117656804851798)) (node (node (lf 7896026205551489900678) (lf 8043735291414593568844) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 117111478853765) (lf 936857580050448454) (lf 117111478853765) (lf 117111478853765)) (lf 15906480301) (lf 116558702215196)) (node (node (lf 1302559) (lf 7305541231908302716936) (lf 1302559) (lf 1302559)) (lf 100344827939109294114947140) (lf 3195163) (lf 109963377180726))) (node (node (node (lf 1368199) (lf 7822320301741961707564) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 7453205263087864905748) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 48934106603593) (lf 3482023)) (node (node (lf 1543675923) (lf 963872582892437562) (lf 1543675923) (lf 1543675923)) (node (lf 4094124061) (lf 765699903489130528) (lf 4094124061) (lf 4094124061)) (lf 15101305041) (lf 10201464856)) (node (node (lf 101715094462613) (lf 112158240014412) (lf 101715094462613) (lf 101715094462613)) (lf 12027664488512367419398) (lf 991349) (lf 7896044218846057807900)) (node (node (lf 53328528777241) (lf 765686709349597192) (lf 53328528777241) (lf 53328528777241)) (lf 8707800064226900869260) (lf 3244331) (lf 12483231802))) (node (node (node (lf 221195) (lf 1026915280154820652) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 5903651740395191353366) (lf 3288719399) (lf 3288719399)) (lf 53332287234073) (lf 3441021)) (node (node (lf 86321931657363) (lf 954868681635692608) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288670369) (lf 891803991590617126) (lf 106115288670369) (lf 106115288670369)) (lf 125909316706469) (lf 864774699392434200)) (node (node (lf 85232590957989897410068490) (lf 116556286525524) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 5436416069) (lf 3227907) (lf 8412634117704157593628)) (node (node (lf 8264866511433774596240) (lf 6051198665889813790732) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 114912724066449) (lf 3522875) (lf 13422641224))))) (node (node (node (node (node (lf 548869) (lf 119860458373196) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 666609714825691148) (lf 1335331) (lf 1335331)) (lf 114912656949392) (lf 3440961)) (node (node (lf 81000833945388945089052676) (lf 94566053969964) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 7674539171474529533974) (lf 1450033) (lf 1450033)) (lf 12765696388745191374874) (lf 702645113813434392)) (node (node (lf 10537345173) (lf 981890279936835648) (lf 10537345173) (lf 10537345173)) (node (lf 106115221553312) (lf 891806189405847594) (lf 106115221553312) (lf 106115221553312)) (lf 1062975421309026468) (lf 900803495874592792)) (node (node (lf 102815008776339) (lf 1026938369899003990) (lf 102815008776339) (lf 102815008776339)) (lf 5973352521) (lf 3178761) (lf 8412670146501176623132))) (node (node (node (lf 1597587) (lf 14362280022) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 7674539165976971395084) (lf 11611185285) (lf 11611185285)) (lf 8043744303020015894674) (lf 3375445)) (node (node (lf 647215) (lf 8265096208204882935862) (lf 647215) (lf 647215)) (node (lf 1499191) (lf 101165136805910) (lf 1499191) (lf 1499191)) (lf 6241820749) (lf 14630838362)) (node (node (lf 84023517546408279781031942) (lf 8043744296414825070664) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042086981) (lf 936845485422542896) (lf 55531042086981) (lf 55531042086981)) (lf 7315742821) (lf 1026904285038542872)) (node (node (lf 85837127663781805736280084) (lf 123153356292192) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 120410282221763) (lf 3326223) (lf 102266124582956))) (node (node (node (lf 13221601413) (lf 819749697698054188) (lf 13221601413) (lf 13221601413)) (node (lf 102266125508770) (lf 5903633724897170210836) (lf 102266125508770) (lf 102266125508770)) (lf 1761367) (lf 3440993)) (node (node (lf 10805715085) (lf 864793390553235514) (lf 10805715085) (lf 10805715085)) (node (lf 33539064422427) (lf 765696604954247194) (lf 33539064422427) (lf 33539064422427)) (lf 1843415) (lf 94568200896536)) (node (node (lf 48929945346069) (lf 8265123241897275113548) (lf 48929945346069) (lf 48929945346069)) (lf 8412670172896167502018) (lf 1657386792527724592) (lf 10469900316)) (node (node (lf 4228112411) (lf 828744803935240200) (lf 4228112411) (lf 4228112411)) (lf 121509793849541) (lf 3490077) (lf 125356540198966))) (node (node (node (lf 9740205138888510980100) (lf 918828889097732140) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577771) (lf 765693306419363860) (lf 130304007577771) (lf 130304007577771)) (lf 53332287348761) (lf 3375481)) (node (node (lf 14161191059) (lf 1026922977138868282) (lf 14161191059) (lf 14161191059)) (node (lf 35738356211743) (lf 87966836310048) (lf 35738356211743) (lf 35738356211743)) (lf 1859683) (lf 774702706844860440)) (node (node (lf 101715631349909) (lf 8265123246295321624660) (lf 101715631349909) (lf 101715631349909)) (lf 1646665) (lf 7986667575) (lf 7896071240443822080028)) (node (node (lf 87046201075363972919787536) (lf 101164197281800) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 5436465223) (lf 3244337) (lf 123158187999296)))) (node (node (node (node (lf 286739) (lf 13691125836) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 7674512144379207122956) (lf 11208532131) (lf 11208532131)) (lf 5839167571) (lf 3227973)) (node (node (lf 112710479093893) (lf 837769594302578742) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124835161333678096) (lf 720658407912374294) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14698569883) (lf 963853892201398296)) (node (node (lf 14295441557) (lf 1026926276210622528) (lf 14295441557) (lf 14295441557)) (node (lf 13356277955) (lf 7674737340853250474026) (lf 13356277955) (lf 13356277955)) (lf 15235342503) (lf 8265096191712208519192)) (node (node (lf 981871590655615122) (lf 117655798153302) (lf 981871590655615122) (lf 981871590655615122)) (lf 114912455614661) (lf 3293449) (lf 963856090218020892))) (node (node (node (lf 2483101701) (lf 14630715482) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 720652912099065868) (lf 1368103) (lf 1368103)) (lf 102762974726248130400632900) (lf 3490133)) (node (node (lf 1302663) (lf 963870383869182006) (lf 1302663) (lf 1302663)) (node (lf 11437512780695877238806) (lf 82469278171158) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 14832853205) (lf 1106040)) (node (node (lf 118209782161559) (lf 981894677983346760) (lf 118209782161559) (lf 118209782161559)) (node (lf 125907571876035) (lf 936857579513495614) (lf 125907571876035) (lf 125907571876035)) (lf 7584194637) (lf 83570937643032)) (node (node (lf 121506572230797) (lf 8053981290) (lf 121506572230797) (lf 121506572230797)) (lf 119860459299010) (lf 3162391) (lf 117659287601196))) (node (node (node (lf 1105927) (lf 8412553061706957799468) (lf 1105927) (lf 1105927)) (node (lf 12483649698) (lf 7453160227091591118868) (lf 12483649698) (lf 12483649698)) (lf 12618104419557713690646) (lf 3424613)) (node (node (lf 11879456905) (lf 900822187572265018) (lf 11879456905) (lf 11879456905)) (node (lf 94905178115550791936065562) (lf 7674737332057157451802) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1761439) (lf 109961363914776)) (node (node (lf 18143619751945) (lf 1008918474234003532) (lf 18143619751945) (lf 18143619751945)) (lf 8412670172895966150788) (lf 974899) (lf 7379472334386467536924)) (node (node (lf 1319071) (lf 828750301493461000) (lf 1319071) (lf 1319071)) (lf 114912724033677) (lf 3244321) (lf 105565599039546))) (node (node (node (lf 110511187435657) (lf 8265096202707324796972) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739076749) (lf 81369766543380) (lf 130303739076749) (lf 130303739076749)) (lf 53332287332425) (lf 3506553)) (node (node (lf 945840594210685075) (lf 102262635364410) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11732412989545260630046) (lf 7674755349754201849888) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15369789603) (lf 819738702581776408)) (node (node (lf 828750302635278484) (lf 1008922871877861460) (lf 828750302635278484) (lf 828750302635278484)) (lf 48933703852103) (lf 1007675) (lf 7822320292945868685340)) (node (node (lf 123705863938201) (lf 7674737322161552801800) (lf 123705863938201) (lf 123705863938201)) (lf 62127843418185) (lf 3424567) (lf 12885884992)))) (node (node (node (node (lf 1106053) (lf 125358553464916) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 7231799293808627335180) (lf 15235080355) (lf 15235080355)) (lf 14698586323) (lf 3293511)) (node (node (lf 918820095555379332) (lf 8043681236124437119030) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879678096) (lf 7305658333195195957270) (lf 11879678096) (lf 11879678096)) (lf 1810525) (lf 11543830572)) (node (node (lf 14295408773) (lf 8043699260418551283784) (lf 14295408773) (lf 14295408773)) (node (lf 13624729795) (lf 101166881636400) (lf 13624729795) (lf 13624729795)) (lf 7584129097) (lf 8043744270026546003992)) (node (node (lf 1286173) (lf 1026940569861783642) (lf 1286173) (lf 1286173)) (lf 114362699792580) (lf 3244301) (lf 8412724189696705167388))) (node (node (node (lf 4630683653) (lf 15033368672) (lf 4630683653) (lf 4630683653)) (node (lf 1324087980348203014) (lf 792710504392294412) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 102762974726248130400518164) (lf 3359067)) (node (node (lf 3288473613) (lf 1026920778652483638) (lf 3288473613) (lf 3288473613)) (node (lf 101167352037526) (lf 7674737329858134196246) (lf 101167352037526) (lf 101167352037526)) (lf 15101305037) (lf 1008922873824018516)) (node (node (lf 6715326495144419672198) (lf 109958679838792) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 117111747322053) (lf 891820484265033796) (lf 117111747322053) (lf 117111747322053)) (lf 7315497005) (lf 105563585773596)) (node (node (lf 990879889489084556) (lf 87969185333280) (lf 990879889489084556) (lf 990879889489084556)) (lf 44535388921869) (lf 3293463) (lf 11543707692))) (node (node (node (lf 581639) (lf 8412580083304722071596) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 7674539170375017906196) (lf 24741897609229) (lf 24741897609229)) (lf 14430036119) (lf 3457387)) (node (node (lf 14027202705) (lf 954865383100809274) (lf 14027202705) (lf 14027202705)) (node (lf 12550750362) (lf 6494019613846566944800) (lf 12550750362) (lf 12550750362)) (lf 1585320401323098192) (lf 123155503644696)) (node (node (lf 10330573015638421454868) (lf 1026932873280389196) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 98530627489893313900199942) (lf 111830139851395718072385586) (lf 819740901605031964)) (node (node (lf 1318945) (lf 7305649318299359805448) (lf 1318945) (lf 1318945)) (lf 130305886822541) (lf 3260711) (lf 125356808634426))) (node (node (node (lf 900803497552822404) (lf 981879284820557868) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062944631225090188) (lf 7674755343157132083220) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 48933972287513) (lf 3375485)) (node (node (lf 46731190509573) (lf 918839884616663104) (lf 46731190509573) (lf 46731190509573)) (node (lf 1441187619047702560) (lf 792723700276658212) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 6778560549) (lf 7822284261949826400280)) (node (node (lf 1269787) (lf 1026937271326900308) (lf 1269787) (lf 1269787)) (lf 48933166964745) (lf 14020074998952721350716) (lf 900805695434719260)) (node (node (lf 123705863905425) (lf 5534689831825006821388) (lf 123705863905425) (lf 123705863905425)) (lf 101553901350691461298454544) (lf 3440955) (lf 119860189937736)))) (node (node (node (node (lf 1204359) (lf 119861129461846) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 675616915825278988) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14430134467) (lf 3178833)) (node (node (lf 385041) (lf 900819989085880374) (lf 385041) (lf 385041)) (node (lf 1507492) (lf 765694405930991638) (lf 1507492) (lf 1507492)) (lf 6241869853) (lf 12886007872)) (node (node (lf 84022336846697872777953286) (lf 7896161336625625464904) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235375299) (lf 882802289893998640) (lf 15235375299) (lf 15235375299)) (lf 13355992207901063725098) (lf 963853891194765336)) (node (node (lf 15944730714125) (lf 1026943867457142880) (lf 15944730714125) (lf 15944730714125)) (lf 114362699792520) (lf 3211535) (lf 1026906485001322524))) (node (node (node (lf 11074084997) (lf 917610) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 7305793435686459179020) (lf 1400875) (lf 1400875)) (lf 120960574963860) (lf 3490139)) (node (node (lf 3288604689) (lf 7379562422871689527354) (lf 3288604689) (lf 3288604689)) (node (lf 106115288719513) (lf 720660606935629850) (lf 106115288719513) (lf 106115288719513)) (lf 14832738461) (lf 123154362990688)) (node (node (lf 7896026205551422750854) (lf 8265096220299510841420) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 125907571875973) (lf 130307430383788) (lf 117658213859356)) (node (node (lf 2214846491) (lf 630578720528236552) (lf 2214846491) (lf 2214846491)) (lf 100344827939109294114947084) (lf 3244315) (lf 112162400469046))) (node (node (node (lf 1630343) (lf 8265042159511796252716) (lf 1630343) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 7674566191972782178324) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 66526426882133) (lf 3359091)) (node (node (lf 1812111379) (lf 981886980462428218) (lf 1812111379) (lf 1812111379)) (node (lf 4362575917) (lf 7674638256163890004000) (lf 4362575917) (lf 4362575917)) (lf 15101304993) (lf 10201530392)) (node (node (lf 88520954929289) (lf 8265105231896812109908) (lf 88520954929289) (lf 88520954929289)) (lf 13490512067) (lf 958565) (lf 837755300114546716)) (node (node (lf 53330676293661) (lf 7305703361494888349704) (lf 53330676293661) (lf 53330676293661)) (lf 8707854109071898132620) (lf 3309867) (lf 109964048269376))) (node (node (node (lf 352267) (lf 1026915280557473836) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 6272586621870053474326) (lf 4228259887) (lf 4228259887)) (lf 66526963769369) (lf 3473789)) (node (node (lf 10268876947) (lf 954868682172563520) (lf 10268876947) (lf 10268876947)) (node (lf 106115221553312) (lf 828759099868315690) (lf 106115221553312) (lf 106115221553312)) (lf 130307497435301) (lf 7822320290746845429784)) (node (node (lf 102815008792731) (lf 981902374027870294) (lf 102815008792731) (lf 102815008792731)) (lf 44535120437257) (lf 3318163) (lf 918820093407363100)) (node (node (lf 8265006124671624773784) (lf 6124985642184786214924) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 123709085556881) (lf 3309887) (lf 13422690376))))))
set_option maxRecDepth 524288 in
private def p19739 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1472242c56d090913e62af84f882f701f40bd417d80fa05f21adc05706b50d6602b8358810b01ec042435780ae0d5a1aec05706b908e602a8238846b015411a423780aa08da093c053024d048602981208247014c091412580a6049208fc053023d021e03d80868ccb0fc459f44338ac210ca21bc561086d10d62b084348863158421842cb8ade0b2a244c56d0911121e2b684868cbb15b45ab42cf8ade0b3a166c56f059910be2b0842e8caf2d243a8425b85be096a327c161182918d633686348bdf19b42f7464b8cda193a306c67b0cf1005633280148b5b19942d6459d8ce61672305c60d0c1517f630685fc8bc718342f145c98c1a1722324c64b0c9118fe325863e8c5f192c317461d8c9618722e3c64b0b8d195632e86568c37197430d46518cba1942312c6850ca9180630086248ba319d42e845778d0615da33ec6810aed19e633c85768cef19dc2bb46638cfe15da2bec67d0aed155e3318556802b15f400a4bdf81c2014c5ef4c1f818a00ec0384bfd8ada2ff211ec05d047904de02d8136827b016c09e413f80b604fa039c05900e501e602c80788277016c09d413980b604e203ac05900e92df601f8b7c8bc319742f04b6581762d9260ec3d309c52f6629e82728c872f642ffc6430bfd2e4e01f8b92983703740a1811e9833009c1a74c1783a6303260ac05d039a0ac409b4c13841e08b2608c36108b1303e02c803f00e905ae01f816a8cbf103c32f4c0d81ae02c22f4c5bd0b0d079e5f481e6815317a40544bd181522f440904c0b80ba02c2119c2a9046517762c585dc981301441b983588b4302a42d0858b00cd169e2d380a8980f01440a4812097f305245fc459d8b3a02a25eacbd50469198633d86610aad3016028802f00c5300e2c585e697bb052405c827d0465176615e82b4851f0bcc147423380a22f6432185d90466003c0028bdc97b301442c785b717b117a62f482368b7f16cc2df45df8c86177a307c6650c1d18663008618980317fc32185c28b3f0b24054859f02f52dee05483f716f616725ffcbf705f5090e164824297fb12642098486979f01745e74bfb80fe090a2fac67b0be92fe602880b90382078c08f8be98b66173a2cdc2bb056909b62ef86430b350326064826d17d12fde3358606973315dc334867b0cf115a62ae841108f2126c2b445818b0218ba31ccb9909b1180e33d86388be717cc34286028cd719b433545a58b4a02a25fac2bb060518a633d862897e7041c150458585ea16142f945d58cca17525f8c5cf0b1719942c54b6580aa2d925f7c14903c52fb602980a917a2049a5f5c6850be52d9601680628b2b19d42ca45e58bca0a3232fc5570aee2d9432f4be9808a02522f4c5e90ba92f9e0fa830697c701545f14be58b4202a2309c6650c252f8e106823497c320fc12087da97b3018c001811e8b47168c05445b38cca16ca5e8c5b30bd319942d045a38b462e2c08f457f8afe17a22d7c6730b5d196603180a917a2161a2e0c6590b81174e5ec85d297bf071408f46118ce6174a038c05900e116f633986108b3f16f433a859e8b6b16d432c85d697bb047c0318bdb8b5e2f6633985868b9b078c07c85cd0b5719d42d54bd78afe17625eac5d9015215fc2d24bd381d206522f2c0a90bca2f46339859c979f083c11e407780b201da5bac04116e917c619b84bb0879160e2c185f0842f085c2ad4ba3897e2e8a2b4c4310c5e15a42c0c5810cdd2f3625281dd09b1180e30182f69797022c1f141a782f2069a5d5cbab0be52f26109802a8b0b16143014bc789b2158420786470c5610c25e2c211008a08b25e1c415097a045421f4bc18c0617b634285ec977f18a433d8644977b10545ddc4bd021210fa5dcc2c1176f043c1504bb58aba15a25d9c4b10af52ec608e82ac8b8b1714315c66d0c552ebe06a83068b7716042dd45fb8c7e192c2fd4bad8c4e18de342863697571a143334ba98c4e18c63428630974f12fc04581f3036d2e9610c8248974707c404581b69743159c2338b9f823a112a5cec4bb0a720d041ec4b9b89ae2e66335866d0c8d2e5e2b0845d081e10ba5cac019004e0d225c9c059019e01c25c8c31707612e3e5c789f506e227c25c7c38706ea27ba5c6c615171719642da42138426156a1b2c05f06c92e260738426970f12dc1ef4b85839e13420b5c0cd00b205ac038415982b22e0e0718118970312dc1f14205815602bc10041ff840a02b40ff4b7f8a7a15ea5bec059019e01d25bdc6730c3d2de607f82210055138e271857a96ef13742bd43a986220ea25bac05901a20e5403a43a987860ea25b9c41f08422dbc14f4b718aee0bd433c867b0c092dbe115822500552db62b2847f0ad12dae29e8b69897e15ea5b3c49d0ada0e9429484850aee18dc5b2c6850ced2d8e10a824696c315b429483a50a3d193633d864c96bf15dc2f0865d0cfd2d7629e8b5b896e15ea5acc56d093a0e942444b578932121a5aac0e701da06d25a9c40101612d462ae856308da15a25a7c0ed031d2d362ac823d0a252d2e5a5897108be260a5a5c46508e2258a3b4c55d0aca15a23afc76905b20b843af47698ed20b744634b4985c20b8c42c47518ed20b7c3a84b478832106c0154b45968a14ac41f4b4584521ed25a1c56f05360b9416c82ca968312642b6841309092cfe29784a30779096e144853104b5) (ReplayFast.packedGroup 6 0x156422c46bd8d66016435e89f499df0a141194ced8d660d9c02f8379071a25fc59e4ceb897631ea35ec47b08de118c35c8b610d791ace02f805906e21acc674c38b13c51ace1c586b299cf16bc08f4a538292294a359c37107da017c02c8ce708f611bc23e84d508c61acc35e86b90d26274425d816718f5339e1b8805900be27c21f1c53d01260f8a66cc4af0af510ce2b3840f19b210ca5e0c52d19a92e1e29d857a9703103c2174b6180be016c20a8458931b279c0a589c692ff02ac2054945896606140da4901879615ea46dc05d00b60ae2439c6890d4a047434c45df84520a7a2e1c4eb0a250bae0e182ea85ef2f0417b45998ab2086a136c2d3049d01ce01d80c500e5090e247819482f7085c11e408585920954042817b0006003c13640858b8617042ef859904860014042426d84f609b218fc31f0ab51e3606280748a3b131c28e46bb836e0e0c07281948a9f0c7c1d5451d8ac61474262897e8a3b158c2a5854d0a9e159467389010d7622b42ae84c90162147446d898d09061aec16882d3047e05dc3c6894516b22d8432a863c8f1b02c41ff878d0492023429e8b808f1b02c4012823b031e0ae415981e901160e0c0ae81388a3b263416c8b67128a2e1c29e88730f1a14725c3c3ff131a120c3c6851d10e602345c0cb81170d1e360bb8179174e1e32673c8ad09921aec05881fb17e9339620a855a8aa700f403b44f9857a0a82215c553085613e2670c2e319c1338e275850099c314dc04183c18cc6186c1e04cdf820a0a8a3a8c4a30ea2199266ec53d012609d2197c32f067e00aa60cc0191831336e19d839c8ba7174c0334cd98c4e335e318844a956b03c42184a17956a28741da8a16956b0edc1dc8ab4967f0fc459f4cd599461362669c1f9060d33461fd84e48aaf155c317842e999f129c6634ccd897e0f7a665c57904e9332625a8c7a998f314c2be4c6789421574238867d0afa18bc6334cc5874a1212661c41108612ec62b38bb0997f103c230843098c712a42b3811d08c203d42258ba9975210c22fcc579036d14762958241059e147432a85f88bd30fa42f44a5b848228ae631851c944b289465f8a5b033e28aa512ca25157d3306317866f0ed1289e0d18199144d31ae635857c94ab322c2174a2594aa068c5124cbf8332066c5034a2f833e28ba65ecbdb023d32ee06982969973011c04c42198432156a65bc6030c8a136265ac0ad081132ce06b84089963034c0e780b0848f08441234caf804e32745a38118980f03346034cad807e01ca655c4e909f132a624e8b998aba1da416f8b9896e30b7c1448b70994f28440a689f6994b03540638a0e97f70edc043426d84aa02141368bfa9947192433e4ca181ba03844fc4bd180a62f422dfc0dd033e07140bd85bf024117762ee8bfa993f01340154c9d89e2156a64dc1d101d204fa64cc23f05a1325e25f8093037523060fc83028eb71d6c17088c0978f15d422d8bc6992b103c22d8430992712d42bd4c91896a10f2647c337088917c620b85f086a3105c21e4347868e00741a84c8d81960262645c62f0cf9322624c84d8990f12bc20b843e990b105c221462584520a8a258c4b1012606140dc451f8a5619dc312851e99070cec640c415088131fe19d844498fb15642818501009a0c4c1a44c7b882a10fa63cc3410a0d31de09782b498df31bc2184c7583ea0c0a639c64509ad31c6277802a98df18bc3378bb498db18ec635c62b086131a632286470c52319e33584310a9a2ed21dfc3f10a5e0efa632c4ef09da00aa631c6250ced313e2388431085e03c419181bb07c6075c1f584da97ef126c62741f397ee0bda0f4c1f303d202c2630c1150545317e291857a98bb15dc2a48bb498b7186c31e4c598422092262bc18505a531565fe863b18a719ac5da4c5189d21482627c4110911015602a86170c262f5c5f2800b046931365d180b09897011c04b4c4985920bba5c0c3ad07620c445c0420181aa08022f4c30d06f20d642f48066988f073c592c0d501610bae13f82f305d52c7e01880bb070a019a58ec27f05e616942ff82ea870712e40dd436d86da2c941c18b1c86db0db41bb8b1e988b0744074818c988714f41f04c41891e2d3a61fc1c90552047a61ec50b0ab530ee25e857a86370c6c18c855a98730f342bd459f80fe0a0c2cf45d38ba608d261bc315069130d627082029867075409b4c31819e302601e8c08985f058c5c9420189c20802616c4bb0af530ae16481c702f5305620a85f097e316ac07d4b5797e2079207ccc1501f116b62c585ad0b662d5c0324c29897610fa613c38b00cd309626a81e48d07031c3414c2384de15ea60ec0290695169e2ce85a70b0e186460e4c21842608b260ec067000e0d5a60dc121182b16bc2d44c0982d201c2603c03f00e12f76305857696d314e45b44bd5810a165c2d680f896f3032c1e7809896af03ec22e8120969315dc30582f6862b0c54189855a87af011413783d7013105960668165007a01c259fc67d0c92135a3a8c61d0cf91a160a48bde8d07102c60e84068d0301545ea40a980aa02a233fc10b16f1090e03f8242851f09fc147467b8382306a33cc05f181919d60e08c068ce707045ee466d87ce3022033c05100cd018e028806280d30144034406580a20192035c05100d5147e2b5851e8a4315ac290451d8ad6)) (q (ReplayFast.packedGroup 6 0x14944d646bb842a093a35cc46f08e2116c49546b788de116c38046b38ad61aca35ac4650e191ace2938cc68d2726bc29689aa8d231194663468f89721aea042c27f01091a362558ce08b3f071c2cf43d18ac60f42345c28318910f5629383d4834f0b740d3468786f2277a33dc40f18c50a3e05f828e87c712fc1f146758a4e32aa304c4a1192908060e782008bbb014c33d45ad8aba2db2121c1d3048516ae08384f88b5300ec3c6459783a631022c9c24900520eaa26bc3f109ad145e2c08b5089c70c8c1cd44dd829233ba226c30b06b50f4620783d0885b1d6c16c82dd0ec9101616c82dd0ecd0f461e8845f17510f561938caa87a70f4c1ea852f0a5a254a1eac3d3135214cc4ac43d38a4a14a4293895487a3117c207844c804300845178ac2878b12d421f436d8a2e0db21d4cb8f06f233d21bdc7fb06db146c41e424381da090a1b5c5b502490da6108822c834f127c0d343558ab60c54194c4f300550a4e187836485030854124403980720df427b832884cb09fc061854516f500d6230846708da25ca00ac035002a0de402d805906ea272a0f2c4bf037506c625d8442835f14e45ad40fb8936104421740c98c52191426d40879946136a027c1c1017e2f4201bc4270ab500860d1819914510056064801506ea00d200ac02101ba00d4078836700b601640f281af13a605b40e0801507ce0d541f489f50d1e04844f98b610b6206c4346859513da0c9401b868b010e0f144df401583ca016401080f100b606bc0b689d300ba276c01a83670156013c132836b13da06c407d89f3137e0c3400a81a307661a1c1c1840484cb016401080f100b605b401a836713ea0da435989ed0d22270c27241af806a1af427081ae84630bec26d86490c11079602c803519f200d41b3802100b2050c4e986bd13aa138c4ea80ab1202101200ac03300f603740e08087016a165c2c985b3002a1674118811e81f7275405583cf080a270c2bd40c986f200d606480fb006906c6011801707860ea46438348835b0a2416f82fa81f703ec1b3805f13c633d207dc05f06ce33d405584e30815032601a80c900be0e3457640c9806a017c02d80fb019206b40d881c107162ada0d8c0350042053c05c802d00be017402d81e515f62adc59180dd16ca161c5ab85af09a619d46808b3c835b07940d680c901f600d4010805f00ba016c57d8ab701ba06c41788cf717f106c6078805b00be2adc06e814f017200b41b380ab0046005c1498c97070a2cd403183490b1210a45f841ad819200d4010814f01e2016c02c81b0819303ec01a8021029e02e405780ab00be017402d801f002e065c0d1819903ca2bec55b8a43159e070404a818d04a20b140d680c904ca2be45878c0504120a042ee41ad80b6017c55b805d15f606b41198b2e83cb0e2c01a41ad80be09f41428b1881f703ec0e0805b006a00840a7805901e20d9c0f28b7709ba06b40b68cff03761a1a0f2c05b00be053c05c802d06ce02ac20283b3070a2ac403183cf0b1228642ca808681f703ec0d7c36712fd03ee01a8021035e173c0f280fb0b16053c05c802d00be017402d836d152e03742d68afc86db03ec0a7805901e20d9c055805b16ca05b434384070156017c64b83cf052e0db20f2c0350042053c078805b00b20e0c0d681b182da1a1a0d7c4d3006a00840a780b903ca06b602f8021006a03ec0d1836716ee27541c28a3e81f7065c0558017012e0f4c5bb403580be01640108693006a27c2043c1a3016a021a01ac05900be0d9c0118017006a10a4237842d08ea27ac1a480fb096e1afa07dccfb0af500d602c805f00b627240a380f1015e007c35a85a9137a00d44e6818f035e06b40b6868d18f61a3a01ac05900be016c4e4814701e21ad42d489bd0156005c01a8097012a14f42bd805f00b20f441ea89ef06f627aa01ac05900be016c4e4814701ba071409085b10b5616a44de80f1032e03ec01b803513d6275c0d8816d0d1a1a3c25e8c7a836302ac1eb81b10af516a602c805f00b6272406e85a9139a071460d89d08b5300cc02c805f00b6272406e805d13b202bc00f818f032e03ec2d485af187e27a235acc870d6a130c35b847b0d711a4e02c805f0d2627bc1c389f093a300cc0cf80fa9387008c00b84b513851a4e681805900be016c4e4802101e213844e8814309c2016402f805b13e205b423486929a0f1404682c5590885340e02c805f13e2340623184690d7d33fe05583d3080d19ce154867296af05245ab806299db09045a14b378ac62ed24f1c9d513bf0e141c68b368d7b0de402f8059171d008601083790d79083610686808d7b008435e805f19e91af635e802106ce017c26e89e3070a277c59b4be385022f8a4f1c38d0041277e2bd89d581560f34203402180be01640108b8e938712dc1a440218d7a017c02d805909c200844f189c713ce273c0b984c719d900861b380ab080e1af44e18cff00be0164010869799f227c2010c29d06ea2ddc02c805f0156008429e83d3052e09244de89df13aa1a5a67fc3cd16ee1af24eac25504b2275267ec49b198533ee0118017069a14e41a44cf986d627b235ec6bd0d5133de1548b2e99eb0e2c1c68b3c94eb18a421b49c399ea016402f89c3071a29d267ac37906ea01644e24ced8296112434746bd89a633b41b3897f0d7933ce275850299e3) (ReplayFast.packedGroup 6 0xeac24a4a559a4e29544b54895912a2264238889e97bb2dbc08082a0975b2f745d648cb88f6232a684c0eb0ab533a61b88ce8999b140c27684ef05462de6080802a90bb217c238885c808f011c5bc4c1b802a1a82382c7050dfe11fc490470588f211c4382495389460fb426d46f99836254c684897288ef11dc37c4cc7897a2d1c0158103087d242e0498ccc91eb041c15248b5916a22aa478c8f111ea23fc237890a91e323c423a847111e51ade35b8cc6999f012c61b4c4381ce156a492c4bf18851a3e0f480b101121a3a436c55d08be333a37cc86d11fd11de23b845f08ee11e437c48f9802e008c02c805f069e0e7237bc46d0e2511de47c846d0ded1176492845d08ee1184495490392fa1cc4230898e90db240c23086fc8e1b11d4240870c8dc721b422f84790dc521b6436846d0dc134ee208849b19f534e664d816c924b259438a846b12491176384845d0e3d34de438887508c21b9a619cc3308b134d60f484e49a43348411647ff8a3214543ff4d33823a2a9a68ac36107392bb61518d15053d18ce0fa84b909c9112e24d840f0ace0474576844b02ee18cc0da8ab58c522ad2698c4b90af534be697849b093a250a697c96b094e252a696c17f05a534ae25c8d298a7e15ea32fc5670cbd349e208841312c90ffe1ff80b08d2315743484b6d8ad612745b64d258ab60ca627883289a3311e436b43318662110a5d2cd19174931562328c548e2f119423f87169a33045468c4d2388262bb2690c21105a1347e1b08396883f107c64e45358a6a149c44246378c6e197268ec5150fd933ee33e863f090d2e9668e82d116ee2e941408cfa9a3b0b4c0c0818505a2340c01484270431192e2af856b0c951c6623c845f0e31346e16182a095db159c5764d198546345e62c82d09a2b041c1614aed823a2bb262dcb350161194e32983d495db2bb424343bd98b60ef265bc17703692d0624c8467196e2d02689c3f1010d34461f88413074a119c4f4487d90fa1494295852710fd26662b6856b1331264e2b6856b1325323e25f8115191d05760ae81610369343e19b8b3c95db2bb42254d0d863e0ec2685c029084d192e325857c99c303c421b4bfd8c6219da31ac4130c6a2ff2578ca791576050c5784c3f805230fa663ccc7123e119c37f492999c224a423087049a1311f44924c558ac63152681c24905a1340620f8b6e99ff0e9420883f113d133ee228851299f30a243f149e9893227a42424cf785822fca67ac41f0ab5338622e84770e31331e231847d0e1932ae0888ca384560a8a5d0c41317410cfe19f8504992b129c4a74c8b841e144a5cbc325172d31ce11e851298e30d841cf4c6389d614124dec5631379251e1b08512927b251c49e461b8c3610ba62ec3bd0c37186c3164b9b97362ed232ec4110cb9031e0da81b9018e02625acc12f05711d9e1d2876692cf10445ac493f803600a41a4493d927e128c24c893c927f24fc24e896698a313ac2ad4915922a128c4904c1b9836254a627c47108ea11e43824c1b88e611dc49a48b5916a11bc44f48fb8942126c4c848f191f611ec4784bff914e11d444c49538e4a1c2423787148d73306c35c895317fd1d6e250875a8ecf126c3b34c418a361b7261fc025084e2d8260dcc41187e306a624c49912d531064af897308d2248261fc45f08ea24a2521c0d51485306e49a845d13092ffe4b2846312492fc625e8bf097ef15746634bf1822a11124c0c72108ce26025eec47f08ca11ec3804bcb805606041694bad975a11b42408928975b1c14234871883d707ac0dd80c502d92ea60da81b9018e080a5c7c56d0ad6266a5bdc67118b90f861d883e096ef0b445d2855a96db19dc31b8b58967f128c59f4b6586220eaa5b0c4ef0ab5219e433852910d314ac29288689107220c2958525110d2d5e5ab85290a5621aa5abc8850a6e256a59ec4bd0212111259ac1f106092c3e11d8afd86ca144a4e4c53913912bee0bb848895f3181417d4883935e14c4442486790ce256429b88828c6b18ec31a8ba090cf14bc298886695db18d431d487d95da14c4296887c95db26a429a8882959f2b3c24e849912a12b3e4c884a312952b0e279855a956f2adc4c8849f0f352ade24c84a50f29253631c8bb48efb253425184a50ef925364a684ab0f2d1e162578417009a012422147838f06126424f87848f07259c2528782956314d43064a3f893628fa54bc41114ab103c4c0479189521e42521c4bf179528fe1938766945f14cc1938a188f23126c2508790928f126c25384a1128d28a62848503068631c250cc56114a91dee022809a863f0c7418f464b8c960f5212fcb5f04bd1de63bd8a190ef2128c3c24a19894a12ac49f477b894e1284254877a812f011404b49f38f1612ac4a149f183be2d22064c0c9086d27be645843693d70c5c1d545fb8bf60b3a348c5630d2127a63018c7293c7034403a43fd87fa02c24efc41f005527665ff8bb493af149c62849d5897e19a433786290c92313a329c62f0ca527461278029076124c623884751261273623884751265272619c8ce293870744074818e937f035420549bd88be331a4bfc0d705311ade23986b692a7119423d891e920300ac3c6c4210ab51d9e2088bf7175a10ba3b2c0f50ad11d6e238843685f32f7417c41f383e61da22aac555059d1afe0ef80868d7b))) (q (q (ReplayFast.packedGroup 6 0x33c10f8070862327dc0678041140a0c4410f80cf00f20f0e288839686230104504820b13f6033c1538a110702052c18880790726282c2248d97171a1132188c0cf043f0afc14c420b940a05ac15140cd8a22282c05980ad041626ec06880cd1b46283c4fd8a030a8a09ec129828d0bd618046ca8a108417082c10e8511141602cc017837900ce17a42c385890b1e283457185d10afe280c13d8253043e0a3427b85450622283c1e183aa95c7035c5078ae307ce36ae2888a0a95c7034c4fd80b300fe2b8c6d4c283140d2b8e0288ae30b39369e0a08149026e27da6d2c15500d5185e1548a068c2b004400981210b6a08d2007c6150c2e2e2c5eb8121001e08d26d1c059019e02c23f3c2c5032e06320b1c07f05062f920afc15f1b4605860b08a0482bf057c0b18a0f0fce281a0b1c16307ce282c28882b29b4705d415889ff1376050415380a11422281c3f38a0f0712368c03547e793f604bc096805b1422369406b80d1140605d417982bf0fde1f9423284690fce2d4c3ef4da5825a016c0584da38b0e18446b24c9f862a327a6d0c1d50271367e10782a287ef030c2a283f686df0dbc5084d9d856228126cdcbcf13f9312e09682b4841b01fc1064b65846e02a430880011895174e1e18b648017000400585d29a13342409c4d9989220ec2119c9f7194e08ca69bc37514212fbe0b189bb06ee2842571c1c3140d1c1604481ba877315ac1dc46f98df21c14627848108f61c3a51bc2f315b9273e57189cf029a2a3246fc0b917dd0f1e1e3857a8dc31b8469b43b98ada15bc46f43b5876a29dc1dc8a0e876b0eec1da8a0c946728cc1418a369b2f070422481249b2b0f9c26a836f07ed362603f8d8898db01341a74bf3876a2fca3a0c471106104a609480ee84630b8425282308313062416946bf85c21afa366c7410d9912162088c6d0909364e25084a50e791d063a081e103ba1cda3a0c7e703b61d02366c6d70d9a077c360474f85be0b843a74b6d8a522db20d3c1df034d21b62b1886c9a27128c6894d9187e2136a6c7c40f08be10c26c6c2db04820a242c24bab81ea10c252cc76917562d0a010c02114b131fe25a8c7e9b1713d45fb42f985b20be2675c10f19d5362614185a29a8f0c9c6a34b718a622dc26c3cbeb16851afe25286be89ef27f427b8a08810b066c0424a298a7228a26c2c5390a01341625d83411a0a31e26c1c56b0a5212ac306478b8f1612843cd4787894a12843c34d7f9afe360612282d09aff00ac0c582d2844713bc1118c789afb15ac2928bf69af72e4c1834cad819a32b262dc29118b5312e2c38062879f0e741cf80c5079e312a6bcc47108f21c8a38dc4790e35031606580c5073d35de0fb84e49aeb072c169448d8b2e2dda18ec31d091a0ec260ec01b183935ce021809a9ae314ec1148cf29adf14ec2814d3f83a60b4a145c28b180912b625684b9031d00ee01d8d3e9adb01146464d6b999212d4025843c998b104c6624d69897a110a6b3c4150879359614282369ac70e9c190458596860b942c24d6189761112553c56109521832530c01d00e929665088a59033629824c6c98d02aa05245534d5f81c20482601c17b0a250a2e601828a9507070c541438f871e0a4a186c30d07d20d626aec0ad080d0b3614d82cc9ab7075409e4d598afe0a3a510c07f00fa28820f3c1c103ce047a612c0c11849274e10a823c8d032ea40e681b480ab03a44e9400d80aa0d6400680130d01355e071813a9aab11e42548bf694db127c53645818b022cda5f9c3e507e921be2528cd48dcb00ac07f82a082b30af45f98d4d1a9e2ee402482b502b20c0a2a7c5590a9e1252370c86f0dca11c43704d3790e221ec23986e690df11fc23c886e8dc71b8c69b4d53820e07aa6a8c5110739353e15d82a09a9b0aec14f4d4b809a235263bc2bd18ed35262b781dd05ba021a406c52f1019168602885a086af0fa41868356995f02ec03347518a5e1d4226bc4a309ad2536250847112990aae14d82e50555294e19d8ce28d17071c34549258966294a3c8c09312491e0e3c8878298f314e463c4aff8a762bfa1a8c4af06a12f060148cae963b157c5e045a380a6168a1eec1c316390f6e1ee857907b52f2601f8bc89563157c5584d478ade12842b082d913dd0a4614880b09a8b12742be4d4380962e5408c4b97896e317a536c179090d279e2538b9692df012c1a445c5893e104407a84310b8a069a498c1df094a1362491c931124611ec4b7495b93ce26bc297895a93cf1494294895c8d2f29b44f38145154d1a1e34386969a8304cc6784af5805603f40c0842115e934fe06280989a7b13b419a850097ff02dc042491583ea0e0a45ac9150942129c48c4895912a22d2582c4a30d212bfe27782230a052bde0e5819495eb04ac0774ad995fe2c141798ad894730cd420c844292a325444b984a31285254625084a712a128d629b83ed0946021a518c195036d09660c081010371095e12c8b031472095c57b42599462094c12c8a34946328c412a8af494a704040c181b88a3f15bc120851e93a7074409c49cb83a203a409b48d5862200aa465c8cb119a11d446a48cb88e2232a4e2c14f14c2294c4e2414f93a6272c0a78a9493a7050c0a289d2912b2ffc23d88949a03156c615c78d1a01300606f8c2b18021a2a365c2c90d95349e25984250306) (ReplayFast.packedGroup 6 0x3564311409f841627ec26a8a10813b0b14175406b940a018615382b113ee08dc503404f805e02cc033403993ee0724119400f871a280c05e8a0f008219e450589f70b12329c4fb838d140602f450780410cf2282c1bc80a1013a027c606805d13fe18540078358800f27ec4dd8149000e281c05080a500ba33bc4ff4007808230344fd89bb14060104058800713fe01844dd81490515001e3398a06800b009c0028a0b000e27e401c83e91b32283201cc00713f203a44fb80bf01b6007c0208123007202c40358a0f194a305c06889fb140626ec0a4804e80d7049403589fa824b0014505836f041626ec07489f7017e014c09183090072058c2d3406b80720c2409180e913ee02fc06d81c100d5048e0028a0b01d2174201cc00713f2009c012807f0102280401c8a0c80d7085c5e84039849e062c1d840078072001c4ff80e913ee071403e8005141602fc06d801f00820c240588da301a6035c4dd89fb141e05241f386170b4500e607489f7000e27fc30b8a03140e0e3400389ff0072001450580e913ee007c02083e70162283c0688ca5137619cc4fd4039800a282c07489f700fa071406d80bf0b122fb2003ca07000a282c07489f7003e0104184800707ce02c45078ca500d6035c06889fb0b0e280c4dd85af0d0a0524153828a800f03a418489f7038a01f402980bf0b4a17fc106868b05de280416286ba800b04b400280e90d95001600c8007000a283c01c89e3137500e601c8a03071a009c003836501d228446538125024500e60028a0f008219e2002c027000e0d9407489f7017e02f450880391376048c65383890b6e2e2c2888bd70b1a27fc00280648073082c01c814b13f5001e003812c82ab2c7c504400782aa26ec1768b8b0b1a16dc5eb8367017e08e41858a030142001a0aac2ed0b7218041b3820b07260e444fd8a0f1412284426a8155037a01d4501430b86ce02fc0028066847332bc002c00504710bb61768a06824703a44fb80db088e329c09142ed81d227dc06d81c9023e0dd4164cca71375002e00580a8800f03a44fb80bf01b6007c02080b10cf2368c05980d3141e26ec4fd81490382047c2d18b8b00021634003420d804a2b8a0becb1f137503a650383110b820c2407489f905da27fc0758025187a282c18581c7017e036c01382c9041a05f41f4848307622832188c0e905da27fc2eb802517c60c2e1368a008613007c02080b301610bb66ce82ec85e3143c2ad406b941e329406889fb137605241bc806a85db009411e4127824e2e341ab40bf804a02fc1278da9140102fe05f816f03cf14342ad416f81da0b4a0b1c1c9140d01864fd81c1054e280c020806102920364503831105d900460e4858b00a602f40b18a010b0e16f408d800900221674142827f13fe280c0b781e7137505be0b789d2846f07240a48003046e161c2de85af023e00440f34237817a001e1c58064800707240038003023e16e430c81e78cda36aa0dec61914120d9c0de8a0b07ce0c2c1ac41bd86ce135405e854507f20ecc4f54155817a0fac50683b507ca0fca03ac0411b4500e603a8317141a0c3c504830902aa283c1ed83b507ca283c1be80bd041627ec50884d507e61884307803913fa2df450185451235055603a80d114c101d603a812d8a2227fa03ac20b13f60d9422b89f70382111c50382a906d63592020ca11008227fc03a8a0f140e07544fb82a9039e27ec0e98ca1017a13540a581e7015a0bc41798299140502f605e80c1063902fe60589fe80eb04b44dd820b13f628440aa85b9017e27dc0de8a0b072601d20dec14b008227fc30b8d96817f02fc501812d137628140de804113fe30bc50389fd050a082411a41bd8bb6055630c8075025a26ec1b38393072a28445058a09089a11240aa40bf825a26ec10589fb008227fc0de827d017e01d41b38393072a28445058a090616003411b85db0c3207541ad844913ed01d609689bb015a01d400e8019181e2dd427b8a09015e357451487fb070228420aac1d513ed04b602089ff09ba02e44fd81cd13ee281c1548155025a16dc5eb8d6498170a14503458585b2161210cc219049d137602089ff037a07540e789f709ba281a11bc0a7008227fc11b81d50d97185c4fb44dd89ba27ea1c6c0bf01760c764fd820b137504b60e681cb13ee2f7c4fc40418082367418e4125971616341c6806a808327dc09280410d9626ec0a4812c8d9727dc1bac20b13f6085e0a58a10824b02b400d8217024a01c210bc12d137627dc0eb814902da1b2a096c1cf13f504960a08d9f008101a62dc861906b901062888a0b047a0a9c0de8a1106ea010409689f7089204942dc8b8b0c3216341ad844d06ba001c50483e700d2283c5ba89ba808314445058a1106ea08f415380ad03aa073c4fb89fb042e11246cb80710b72010430c844d14111b2e50382151402302c4fd81cb13f20b5c3654c0b83aa085c4fb415582aa27ec0e68ca682ab0554508431d9b3e08f210bc9bb0172302c1538bcf13fa00bc11e8511042e282c2f4831d1419302e4dd80b90a22282c1bc806b0b0e074c2d7868513f10a2e4dd8a0705e609fc05c8bcf13fa0a2c128825305022802321c9d300fe2802176c0b905e6190c1764ae3854e08f22e8c9f70b131124508431184fe280c06b8c0a843f274c500416f8416033c188807102de)) (q (ReplayFast.packedGroup 6 0x14b440743f7934e11cc4be437189b62efc3ad42cb859a0b2c1b885b517c50826104849480eb0fc403a43f5893612121f4c49d19890f7e0e78c3487bb071c5ff43318a7a2eca134c269178906ae25d8330829b06ac0a6407b80f628821dfc4151ad507460e88bd2877b118422543b580b22f221cac56113790e4e2b08556871b14cc32543898aba2dea1bfc1c718010dde38b898084bf097c22e4375896e33421b9c4a3077d0dc60e28d5e86df12dc272436b80a607242d2435d8226040c19442f98ade0be21adc10f18f508c60ef823086b312ec5bf43578946364219fcb6b17490c7608e8abc862f18e459b4311882e2eea086c10d067a1102185c29b17610c262b08c6a85df127c0bc8cfa85db1044661848701e232da175c4eb18f10b261918ce081471584051428f85c614c42be428d895203d428b8d8e8517105c3c28c20850b0af4372810b05410986171808309562d7c130427d89e6093a12fc25f08d21c3212fc25f08da11e448f425f8dfe117c38042518d6e24a4490870f08d6257a11cc45901c630ca11bc9d305a1069631f86030cfa19140d284d882eb041c0ba42358ade0a6c330423382a2309210fc30319620c0210bc2170e9a0b643a5421785be0b6c3ac420d85c60b74429420b8ac227ba104c1d30319081e50b8ab283870c6c1b241bd8036009408c417d82220404194417b87ce167a006c3e70019058e160829e82c3012402281b882bf039c4ef415598ca08a4028415381ca063a0a6c0e50396063a0a4c1dd168104fe212842316dd04de0128019045901de01f8076825b31942824125895a15ea091c111014903a608882a281ab13ac19f40cd857a0a7a05fc049007e05c205ec23b0f1a327a054c3610b85029e15d830119760c0a052c2270545028e25480f518d50286443887b07e221aa01ac035014211e423f895e814300d44c2803508e62592040c0810e4a1c5422d871e813b1a5c04e8a4b02a6271a04ec14d028e2702040c0810e321c3a040c4710d6901f603d827b04aa179203ac49d0a520e941de8cc480d7017404f4067931a273a031c2e30a6e020c255825e80c30cdc6b040518a76141a027c18105aa09a40d9404188be00e62078327094e10ba017c0190202031a009c1170f0a0a8a008c227022e0a8a007c78b095212944b9400b8156290c06a8d4b07bd002647d8c4912e5001e0658094800b15b42b08d3a800714f4485400180020a9c00989ff001e2f3c4fe80cd043d00060008005140e003c06b8a0f002627fc00589f700ea26ec00389fb0292000405380a30166000c03185870022339a003c001001e034c002c0a514050006005800f016601d44dd8001000a00e44ff40059b56002c4fb800f00ea0f9c5078ca5000d000600780b3001627dc50381c9001200044ff82a9015100060008075137600140178d9a800b000400589f7140e072403a89bb00a2003c05980090b3a161c00280410cb2369c4fd806719490026000800b13ee281c00489ff05521a6a004c6430003281c00989ff009e0004504800500fe280410a8081141a003c0558d4b13fa0024153800b13ee072405980751376329c030406780ea26ec00780b3184d018608f8bdb18090006027800900020a9c00589f70392003c05980751376018450180d701a6283c4fd837f029232f40324061809e01f44fc8081141a01fc5008009054e002c4fb81c9001e01d44dd80050082018465289fb02920bcc08f8bf90b6e065c2ff809c80c3003c059807513760dfc030858f0b2215fc300854507ea0a341d982510b25018603a817c809f0a9c00589f70392003c0598075137601442ce8be50b0e172c2d98067009e01840aa8a0280cf002c4fb81c9001e02cc03a89bb00a200140208a0f194a035c4fd8a030d0a0bcc1ee89f90fce237a030c00b13ee072403a89bb001e02cc0558005013e27f4017838b0b41013e00780751376034c0354013801627dc50381c9001e02cc03a89bb19de002c03a82c88017002c02780610b7a003c00980d7141e002c223807513760dcc1f3835c80c3161c007801301a627ec06b8a0f016601d44dd8a1107123692009c00b0026013e22b8a0a8027280c03089ff04fa002c223804f0b0e16f43088d37046a004c1ad404f80ea26ec005800f016602ac002845314220ddc027806713fa00c41098c9f14110186002804100c2367409b4061801604bc0308a0b08aa05ea030c00b025e050400780b300ea26ec0308587180a366a030c00b088e003c03a80050b7a28143278bef01b20d5c506844d0ba62822005c005008204fc09c815f02820a9c00780b300ea26ec0058a0f194a035c4fd817514060ac44ff8a0704fa070c5b2400b94220014020813f0272057c153800f016601d44dd83890142280c06989fb02ea01844ff8a07050a070c00540a180ea0fac00280410272003c143816101b100e601c8a0680d701ac4fd400f817a01d44dd805d13fe016c0078a07050a00e204fc20f193d01d605f80cf14060344507854500ea282c1b883e7041627ec04f80a107ed029613f8a0680eb01d450180bf01a2283c2a2838d00b2001428889ff04fa02942f385eb0baa180411a8207041227f401f802b061e0c5c5048a0d06fa2fca052c075140602fc0688a0f0a8a029205fc059017b0104058409d813a0632052c20b13f60a3c50340a1940e) (q (ReplayFast.packedGroup 6 0x14a0d8c01500b601640fc817282cf11845c040bb898a109a02ec4af1909005600a80bb00ba016c15c82c280cb02640d9401581760af400a80650d4104862b68d4480cb02ec0328121037e0a74351833b02ce06c20dfc6af034703dc3564167967a027c102414180be016466d412180ca1a8c08782a281ef145435540f3812614f413c40658d320194357856501e6075c0f786a9094211c45da866f0c92136c1f581c081e7041c02d805902d90196357869900b6016434a84a903461aa403281d702da03c405c845f1982363a032c6990d5e1a540d186a900ca117c05cc4c70d490196254869f05c202ec2b28141002a017c02e805b00b207cc17282e7038e059c0e48a6313b62a6407b80f3017201942c385af024206fc27084e283931594057805b003e0aa44da8bf70d3a148c09282d2838f017402d8ad505522a520d1c69f05c2017402d84d308e2077c1028ad503462a520e0c05f00b20e7a0dfc45f0b02056e254815a8363016402d810f02d9050e16c82cc817706c43448143020e016402d81731836017c02c8201073d02e605c80bb13b106c60cf8141183602ac02f805907be0e7a0d1c2a903e5067e02d805900cd066e083814282f7043c0a1415b88be2e020a8c10f190d052e20b83370361051e16d82dd0ea5050e02c805b02e1049e11782ae823f14e41a084bb1a0d039e07680c681bf12a407a8d8e81bb2d8448040db81b61ffc1bd883a81b7210c1b6880081870004107823d00ee0af42ec815b054102f64d4899512ea259c4aa40b7874a28fa05ac55f0ac225da04fc4b5088902065a38442806b33d44804033806a0202000c0010066083c00085d9047902162ad807d884a01f203fc1ef097206d203ec423005501ee238881a80d322f448982e511dd000601f807101a200041e140578ab21132029ca17040e286c1dd8ab88003016404f80010a1a310a000c03f01be01c405a800100a62f3c02c820f07222e4c04f80db016602b41538c1f180e2dd41b380bd00d214dc0f380ed084a1344272826d096e0c1403d807d1426291c5488a7d1512015c1f3819f0b3d01f603e854505e61bec48888f708ee24141d28af080fb285406e8aa11502292454d81a302f501ee5268a8f15522abc512815100fd01a602c803f041e2d1c0f340538a1a0d9c06f8c0717262f3c60f80590722027c03d80e70a6e156c07680010236036c15381c1010a047c2a28b93179e0a9c01f80710236301c0e0811f183e014c059820f04da02dc0348a3b00fa2c1a05bcae7159628f45378b09028602da034c0c300d1047e58d8b19018629a2073c03f183e2e4c02c809f188603942758c13020a306429e827505a609f203dc059041e01ec04f81e701da09b2034c0690892052c0938a5c8187051c034408587ca0f9c5388a4116762ba40d1823317d2177203dc0df007e01c402c809f039202cc60f8b93180e0e4428681e7188603b4000853700f60f9c1f28acd14822c84586808515d101ee06f8bcf00b2027c5c9850d1886039c27f81e701da109429b83390002106c06d82a7180e0d9c0618c1f00f606cc01f80710392014c0598b930af613042698265023e0a0c1b5859d0bfe187c34583f315920edc511411f95ae050c53240e7807e14a2061c059007e037c5c98bcf183e01c415381c9023e16c42ca80b30a6a079c04f80e701da000403d85a304fe28cc5628b010aae299203fc1c100ae0f9c061807f0c260c345428a4f15560dfc54e407f8b9e01fc0608c2503c62a941798aae8187047c03485b90c320c345898b3115a20dfc53c407f95162a24061807e80d301a408f40e188be11c441040df80b22f3c286820f057a09ea06ec05300ae2a82019c15b0169000606f839116ea0d9c01f8059180e2e4c5e78071183e0a9c05981b3000202d401981c101ba17740a18a270b66173c0f180bd0d86038459982f3164d03862c5844905e62c8a05eccf1017903760e080dd15822bcc5758adf145a2b940cf814708920f742df86c3024e2b6c1628459083a27445774033950e2af45518a1d152606fc0a8803305e62ab2000cc07183e06cc5e782a716ea083c01f805914ae297c000819b01c229440e38a6a81c306fc5398a7b02360384224814b024e1b0c53b8459084223522c5caad08922cba2c4c8430f6e0a243f7457f89fa156a06fc0590a1a156c076809e816b071c15040338332037c05a80330b99155e019819f17f514de01f8059041e2354286855b084a3432294c529182514d60e48d8880d311240344529807e083c02c84f9183e09d418a81e70a7a2d1c1a741c785622f3a0e2c439171107060e381c50382072455f41c78a5206fc0e38a8e8a532a0c53e451788be1bda1f6c3ed0efe12944a740ef884a03ba205c0ad081513de4f984a9094e1e0212ac25509ee1bc422f86ea89ef118423c88ae84ab1ba4452846d115502de01980b704aa037c0cf8bd481f3037407c8bde89bb03c4150437986f22caa13dc55b0542039c64f407f80fe09ec5f244d581ae102a256c447175a24d42338708890f0aec10f4485975a1c7c495847d1309120e29a88810a5626aa22ec1dd08e6171222bc2e50be60b32229c55f08a5115620a8c9088a712944f8444d81de0ca21f6c4a309561e62166c2e505990f0655386450ac20c941f6846f0416136c0d183c08897077c58e43f99016) (ReplayFast.packedGroup 6 0x2bc1ff808702421d0c41187e90db2158c17081db08da1314414856d093e150a09cc2b90992015409c82d7004a09b2090c0db010e0ffc2ae874310461fa41708563098a20a421484b5096e205c405845f0a5e314c090442989920814214458188da117c388454393b2150c5fb411382260cb41a843ff810e0ffc06d456983ea2fd21ffc08109920812089c41707fe2b0c08982aa810f021c418455785a6153602a82b88a8304440be84850476144a29bc1e11299021e043883a81df060c0774535897a10546b38c7b067a040c13e43ff882e2b0c6b4833d066e0cb4693802a86af05dc0c28c551329021e1ff80db010e02bc3f440878b561b6423f855d03c20d5c411841f095a20e42b5808705b20b7c3eb87b105a2048c12282f2810f344c4058c15102e1284043860d0a8a2be21abc5ab0db2078423f8b510cd219bc33886290c92182c1ab8c89035a202c41487b1012624942448c610546205c07884a1197d122611382210a510ffe41883ff1075121e5d9899487ff1d0c24382bb057a1fa436c847f07fe1222243c487053e0a8402482d305a20ad40728211138614a603e836a8a1b0c6c2894487906220ec3a184a5095a1f5c2b782dd0d22208c057848708fe31dc36c44e38f0e12a43cb44e189f20af4269c233053d12b629288388913121c2b58838890f0bec3f4448582be156a1fec0e50231067e0cf84850edd0e261fe83890ee112160cf84a51241116616d8ab082e312fc0b8444d8fa21eac3fb87f50ffa1ce43f8829b093e11261208447874a104c0bc85fb0911111602682008887047444f443382f2348a133c2d305a212d42bd84c504ce09ac182814d054510a66bb80b0884b104c53643ff8a86150411843fd893e12ac48b4389893a1db217dc4a503be157417083890d7e182c2a282fa87e70fcc25584a512310fce3b984a30ed90f9e22183e58546106c20c8227044200aa1efc4c90329016602c81b887bb133c0ca43cb9aba323451843c3925e1c0c2368926877712f408a812318c2088417983150029053e2af814e85ef0b940f082f706150676338860b0cd217d4466893311e6067444c43b7848216121bfc0550d01027604e88bf05be21321bdc1151a35090e25e8bbb021207bc12181b486e306f4151430185a20b040b1830104c631620fdc1fb09c9020625c81a4802b00540404085802a021203ec01500f9015e00a8056806b005401a40dd802a03721aec01506b90a1600a8284843f005410f412d802a04b209fc015027d055600a815482bf00540af4329802a0ca20bec01502f90dae00a8d2486ab005464f434d802a316a19cc0151afd0cbe00a8c64861b00544804291802a0a4217ec01516490bd600a86e485e700545e542e7802a2bd2166c01519990b2e00a8c2a858b00545ee42ad802a3402155c015198d0aa600a83fe852f00543474283802a0ff213fc015145109f600a835484f700541974279802a2f020f4c01503d1099600a8c4c847f00546234233802a19fa117c01516dd081e00a8b72816300540584205802a2d4a015c0150055080600a8b4683e700545a641e3854609ac16841c983be06b20e3c2d300aa0ad20dfc56308be314a0d8c74f0ec60b8c42a41a5802a34d20d1cb7f1749068616d8bf6833f12a42508772833b0b945a182f5047e0a1c1448cdd10bd066e50c854d17ed05ee46588d082e715945fb417181261e440dc83a315f5056e045819501ca24520abc15719fa2f1c313819d0c6d055e0d081a50cb9053e1728b7082830874120825a81ef0b6414d82e50aca0aac3b48395055a11e416540af802a121a055c0251a15027616d82d910a9019e2b587fc80b712b4242405995ee06ea011c01502222de200fc0d30531005e0718138802b008c357868900b203c400a86a908fe236c34c85ad0cd219bc31485bb002e1a94439860902ae1a8c0ee81150d29005e00a86a900461a2435788db0d3216b433786490aca11fc02c80f1002e02bc35140178d5204545e68694802b306c35780150d4605040d14015802a016407880230d121abc00b82bb0d3215942b484c50d4d005e00a8023003e016400b8429023207d40cf868880b3008c344805b00b2027407b80230d5e1a24033801505fa053c05586a2829f016c02c8cc90d4a11b44e240ab80461abc344806708f202aa07bc0230d5e1a2403386a908fe02aa057c569038d02ae00a805b00b2027417e89c480bf103c18440238d5e005402f80590046005c05582c1177206c435480f7015e0d3434386a081ef017c02c839f073a23e4064c3cb187102ae00a82c10bbe019c055829681730b0446040af88f611c43584067983602e435486af0392005403382bb05821a6434485ad0cd219bc31486490d520fac055805f00b20e7419180af0d460cdc20440af88fe016c02c84a10eb6136c0eb814e80cf072435780b90d520fac05780ab00be016c02c80c90d1211fc1ce8067013a263419181fd01e2045435184a106e103261f5819b02f6364c351847100be016c02c839d02e205cc19180f103ae032205cc6af183602e40df868908da1ab402f80590d122d443348629073a0c8c0f1869502b61a8c19d80f683c71a24223801500b601645f381f5057627140a7869910e6045421986a28393016402f839f1835071e26586a6838314cc09041bf802a0b040d84053823a))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c22642a785ba0b6c399427b8ad62e620fbc2d905be213a0a2c24114b102ce1718d54810f16843674001810e000405980d986760364112822b01f308042ad84ed03f2110206cc33b096d02ce0598001010e089411585908167021c000827b0b1d00c664685f8805b0ccc6c24001815e021c6b88295005a132405884eb04f603e41158031139208140598d090002142415c8511073d000604384eb005a132413d8d71016202bc14a80f9045600c44e482050166342400040b38b5601bc0fb80d8806300b40438d7104f603e462c8c51027e132405880b30386170c68680c3028a13fc16885a7054e097c4ee8b1116162c4c01885e8854f02bc2df80871ae200b413d80f918b20b442d38295099202c415e81f715b105166288b5b18f903e60a28502805b00b407c41d598860462016c08718a209ec0a2813f005a0a9c27584ff09a202b40ea840900030ae42888000854f021c628827b028a04fc1158225005a338c29b850901d60ae4288819789a232d41cf414598a235c406685af077608ec2ab40f9810e35c4057829518a209ec07085bf0a0604fc13d8c59170a0b442d385c0805b021c6288d7109d609ec07089c90a7236142e58cf3018601ac1408c4301da03ac05785bf010e35c414a82a70bb20b442d385c1158e299c4ee8a9f03fe00b40a2819701f1173602280490375172e27585c3061e2bf22e0cb09146e2c0a2dfc7ed0a361f7a13dc08704f616f620a8c508b770b7c16c87a684f716ec04384eb06c21e342e1823b04f60ab463145bb810e13ac3c684db0a0509fe29c827e8b730d046c245b78ad620fa07ec0fd01dd16d61f88b148b6716cc4b884a3128116ce2508c948b6335e44b8847f0e2516be2758c6301aa0a8c18a80851711059e07d86d5103e201c2538166885f03ec21784a71291169e2d3851b0f561ff412087d08b4f2f843da45a59036117c41245a38b46204c23686d08b47117c23c86d28b4311e424087f28b3f3104367459d900612ac39e459b894e1cea24bc7eb0fc21f8c24b87e480f701ec41a44b78a0a0a8c27684b68b2b038c15c459385b61ea2000c0010a0916461008c508b1f13ac6318345066a2c3c15b450389d6140c6318539199e0a8a2c6ccb3175e10222c5c7d305b61eb22c3c1f90c4915a62b5860d1b0621a22a1c0f114e9150660f8c07036514de13d832f0a010f461e884a10946200a1e8c3d1102914d609982b88a6711c468c45098722030c2e14097812e09d2031c7ab0e72018c3f844db845e13b4156427f8a120ccc13f44b789de07e209cc2d1050204e224bc56b10d911662c0871b12c110a62538bf6884b030c1ce440190ae0b6c46240d98136036210bc6d908fe20c2051c21701460b74171884a87ff00a400e822c87f3105c25782098412039424a43d18942129c40443bb89e6086e11d824b04350d7623f84650da50bc60f881b485af0b843ae42bf82f22db215bc2010ab50006000839a84f30d7c21382f081c303844098465102909b600e827883f7015416941f9822e0b5a0e0c4bd0ab20d7421f40a385c2085a043c087098e028a0d1c40100e1021e05780a3010e14542ae81a301b620d43f6874705c2077c0e086dd03fe11fc0fc881b182a203c4db853310dd07e623f84a501ea31a449841c198ee028a0d1c0a3010e14542ae80db106a1fb41b08535103611c42d586dd03c2068c2a48541083e20fc151852703820b6416f87db0f6a048c11082f28383128466a41a3810e14542d585370db9044e2b58bf68147021c28a826d01b6044c051881b096a046e264820503f602c2051c0870a2a09b4089811b01461f6c16980550b35028e0438515104a103c136811302361b74236856f0ad21d1c16e84a9014628bc2918b5b07f1046e0fc82bf0605044e0438515104a036c136851d0fda046c36e846d0346206c25a81130e8e125c170882d0ada127c62f8bf68227145436e81c10fb62d44335855d02260b7c1dd87b483832d4433486030cd6157416c81130e8e1314212882c8227044c08a882d00c2070440741a3810e09b428a87ed0236209436e8b510cd218a428e828d00821d1c40784b9056e068c3ed42b78a2a2d44334862908da0adc1a9c4c510590ade16c856f0936362c07d411b810e145441280db04da046c40d84b50851046e28a85ab0e8e0af4254829f0542312c078810b01fe0ca408d806b000208141d0411b856e144c08d835307a109b606d80870a2a09b41ff8121106a209436e81dd094a0c5a1ffc26d010e145441a882507fe206c15e8bb687ff021c22c8d1d057e0ffa22cc0870a2a11620c5c2d3053e0b442ec89c30316122462c445985c211942b184a50aba1acc41f43ff88ca158c5da86690c521374304426d810e14543a38825015e021c28a88350b561b7423287ed16a207843378649191220b41368113103509b60438515106a1b743f681e108ca2d443378649191220b433486290942010426d8b81101e0fac1918c5707c61f6c3da856f08b10486090898308da1c8a090c47f08ca1c72043c087098e02bc090898904da1ca4236856307fe1e74043855d121a0b842628995132626a424f841316ce2fdc5cb8954892f105c6438c9d1586004c16bc105005509b60ac80db010e0ffc090879d121a0b844c48429098a125c25a84b7132a25d42b683d30729076e20780a28243) (ReplayFast.packedGroup 6 0x1494406435380021f2a1a2c82308ca20c2199c83508ca209217dc5150e82205a17ac2f50f1212944b842f5894212a43cc42cf8ac6159445642ab95fe0a3e11e80a8850f2504255878884f708841554273873e0e841af834e84c3089c08582a284b7134c15042438ade15ac3ec41f783ee100211cc6ed08f2229a0d8c4bd177a06a61b08415047231ea0cfc0230541061e64581f282f71674254859a82271e1c271896c821b10540868c1102560daa06ec5650225025e2ae8bb50ad219a2043c09704e5019e2508bf680c7018c6b880da80c7018c06d819b00c6036c03384c50992021c06e809d82a60b4a043c067010e018c06d84c7013a1314199853681bb12d41e28a39030e0a8a033c0dd010e06c4031800101b60274275850900ce15741f9867d0b8e18740bd856517ee067c02d810f0546328c2ad81a1844a08020cfc0db09d63394031419d868a0cd4015417b87e6226c422889d0eaa224c0bd889881bb037403180db033712f408a8a3918c210fc0c3c41b045d0376031808701b6027406e808700c6036c0ce8bb9030e159404e850900ce2fdc0cd84c7028a1314226419d8f560b8c39c419b81b613ac672805a830f021c29b417b81060b8c03383f106e61a341d183a50646225c02e8417095e125407881770351040e3fa846d0d9d037639c84ab0fe1021e0438d7102f5021e043851b0a32018c081846901b9040e08180870a36018c000817b013a1f2c43384c51332203c3da87ed195220b2093c1270efe12743c941278956127c4a440dd90760374412410380c6021c25a8187020615ec29f812703ea04546308a39036a060411740dd89d610541df8455066a0372093c1450207061c04380010a36147403184b5033607d41218d2909d6040c08a87cb0f6a169c3ed86dd104a28e40da829b05b604740bb82cf0bee2bf42f78126820707d425a8cc9077e130c31981030795066e0c380870a3600043e5883f101e169c3ed85a10e8e0a6c25584c7104a111c1a941878a361464031809d1075051624682d2813b13ac2dc408782f635c40bd806309d616e428d855d013a0e042348481070e11ec4c1872310f226944a78bbd010d027604e817b00c613ac2dc88670a3600040c38879028a242445989a507da09ea0c3c09d02f6018c27585b90a3600040c38ba507da219c0cd85490ad62ed43d0891112b219bc0ef864912a5066e32b855d0c1a19a43b48847112222843ab81df146902760bd806309d616e428d855d013a2e940cd8381070e11ec43c89a5129e021e0438798833702745d2817b00c613ac2dc851b0aba2ee42db88350b3e203c3da85a10e8e077451a409d8a3602740c3848108f61c8a0c3c51b0b1e05ec03184eb0b72219c00087cb106a203c3da87db09460b6c0b9417b8a36146441d412985460a7c08782c281f733a41bc89e48167061c094409d9772018a043c56b0d19018e06d8d7100c61fcc031851b1035018e06d84eb076e018c059819f043a027407d845f010d03ee3ef850900ce00040d787ab0f7a1fc42538b98813b1f7c0008ba50b4e02740bd89cc813b2e9404e850900ce15740cd88b50c1a15dc5fb86690bc6159407d825b1089066e5d2809d0a12019c1d98d85033a0c8c250819a833f02cc06d8c6319e614e40748c3681670edc031850900ce06c43ef819f0e7212a4059419f80ce00042ae819f0c1a19a407d87f90e7211c417d40fb913a27343b440b3872a021e26387f480c70edc00080fb00c602cc0d084b903ea31d4160829d00ee021c36781b5139627120d0c7bd0aca1ff43d58ba50ff21f4423884a105b635f2059c06301f60edc06d800118c633cc1918539127e02cc63a82c10f7a1fc40438565094e2ed415185430cd102ce2848001174a22d4201824d01660b043f887f90b4e021c2da40b380ce23d41528c4f01e2082c21b862f0cde02cc16d8769108902ce46688890b5a1bca031c3b70a12019c06d80010aba02cc0d0821d04561eac39c828f035e018c3f885a704c20b4c150828701ca334c08c428f876e03ec06d81a10e7212a42ae80670f560a3c33580010f7a08ac1128509016613ac3fc84710b5a1b3c17a802d0fe2026c201808307e229120d0c001076e142414f80b380ce0b043d587bd0e721b3c2b280b281f700041db889d01b61594431850909d616bc0d080fb08f231d4160870681f7218c49b850900ce2ed433486290c0603ec48d84a717ee0b6c46782d3030a05dc4b3892c81f714e46c28bb3064603ec49641a190c6142403389cd12662e9425081a1119d16be000889d0aca019c3ba85bf05c635545fb8707017227322c8c4c507bd11d623a82d905be214223ac85905b6231a1dbc59108ea146c06d87b50b5e1f6c16d83b7094e126c407882d0b8314e45d945af907e2da4169880f02ee0614192876710590ede000851b01b61f2c2b285af08ea0eda2c8c0db0a3616442dfc4a90942140c0d787988b23036c28d85910b5f148c5a28cf28b23146c2c885a18e8e0b8c3da459188ea146c00087cb0aca0ede2db8bf682f7225449188f110ba2e9414483b702f506765d28899123206743b44145974a269448488b310f20514471458f8ade15ac47545098a1224dc29588628a6f00043de40478c66011c48a45098a4a14c443045038952129c3bf444985c60b843d443bb85361122199c7ab0fa2)) (q (ReplayFast.packedGroup 6 0x3a460a83d3178630542ae877d0c1a19a410b876881d305940b4806d00ce145403181a7022a0684074814b9062126425188290296202a0d3c165034e019c0368515106212943a141a782ca01b403380e9034314541ae883082cb05a403680670a2a018c2ae8165096a0544087835b1072208c414806108262d9c405416582d201b403380010342011c031851502c90686033855d00c605a403681c90c1a19a425a8515000206a40bdc6d916a2208a0b2c16506f105a6036806702d20bec0b4806d00ce145407488170a2a1284418417389e20d7c19584231ac505a60b4806d00ce145440b845f070105a6036806701d2145440b849b0243131441440e980da159403385151afa20e2036c06301b201b40318d71024203dc0744121974a090a084c06301d303542b5856d09d620ac04280a9844a0dc2036c063139201b41e8800100c6019c052806d0aca15743068669015205a408382a3044a2ed414780e081531574306866902e614cc40a85ad0da102964e4837280db0974031806d012f0cec63f8c91096e041420c822e80db018c000806d012e12e40f78107036a0e0c07489c9098e35c404c8c9b1aa5025e0368001017501b607b8063012e159403685510ad61b6c3a2881901ea11e4637406d80c6025c0368172812f27240bd406d898e168a033c35301520294036809700c620d441f856b00ce148c2b983d310fa0f2c687809312ea01ec3b489d5081e104441284cb1329019e41a856500ce04245de8061104a2c144074067906a01ec033881a81530294036809700c6000467b819b139216cc1078aed16962f3c05440a58aca01b404b80630aba04841f6810f02a201844cc812707a618343348bb5021a0cca036c4c700c6025c00080a5034e041c0f784b9070606d464d8d5302da01b457681a1167a343c5dd8201044232e20d0c1a700c6025c0f781a1104a206c1ba823c834f025c03180f7021e054403083c5081a203c41f855d16ce20b2052cbb9014906860008063012e048408381ef097206d41c180e9193607ac4e48d710131048604b80dd01ed02961608c7501ed025e0318001012e02940d882cf0342025c05284bd00c6045409083d310fa0cdc1f3412180c6025c05281a7097a045463d8121104a20fc41a856b17ee2c1424c880f066e017441641a1812e0294031833b022a31846b4822b0341069e05280970002011e25e811506f6318404f81f5122a011c2bd870507ad029604b81a710360d4c41f86dd0aca15ac23c8287106a12842d6831917ee148c43e83cb012627542068411132a24942ad836b02fa0292143c287098e209218cc83f0ad60d4c2b283d30852203a143c6dd08f20d4c3b486670c621594140c40f173d08f641f856b07a621b440741a7812e018c4e481a70b6216cc107c25d1ae22e942c78bf70b1e00042ae854b0aca22e44238a5b1119069e0008097017713ac2ad811301760b0c1628aec817712e426381f516aa02ea089c029063207ca074c5cd01d1025e0d3809701bb03640314097812e069c12e80630002272408980dd070d044e143851d07462fda06ec0a9047a083c1b84097834e097400081130b62025c3ab80dd0f41025e0d3825d0002025c45988a911721bbc2b580f518cd097603189c91ae2219a04bc5650b62044c0d38063139235c412e8769012e2fdc33489790aa218a45d5425d8aca025c39641a78dba1d1c0d3825d0dba20fc03180010aba12d40d4882516a219a46c1880f02cb0fec0b2425d86a620fc2b58565106a129423f8bf707a60d6443e41c9896a148c1e983fb066e17c41db8396834f0a043a3881b0dba11e41a9856501ea1da43b286690c5210c421b855117ee148c1e984f5090d03de03180010aba05a40d38d711392219c05c84c703920ecc0bd85770bc617f424b80f70e7a1f0440c88030f5a020c67c8ced04ba32643e940f78aba15f433585770bfa160c2f183950f861cfc3d7880501ee0a2404187d5193209720e4c06302d2069c2638d71139214741d1828710ce07220d3c169034e14541d988170e8612b425483950703131c41141a7834e0a063a384a91035069e0b483a3098e14740d381c98b4a2fda0d3c52316b60f4a0b4c0630002157408983811ae2272443380d5034e07240548281047a0094112816318c60c8c13e829f05461034078816918e20fac2cb82d5048615f4306862b0cb610d42a38cf90f5907260008063070213ac0e482c10542058c07f8225045e0d7c63944018aba15f43358b3717ee15943e141c980c60e0407081a7139235c443381130aba1004303857d0ad620cc3a287eb03921eca200c0010cd60fce59b87690f85069e0318381139235c406a8867022600042ae83f301520a0411e8025044a058c631832304fa0a8c206841d01e226642bb857d0b2e172431582d5086a235c4b8878911fa069c4b440d5845603521f9c001059e2d2c0318381139235c4089886717ee0fcc2b587a087e7025c41f4381822600041f68515106220e440b87c708e20e021f6c11306a6159441f856b00f62fdc41d83cb8a4e20fa0b2c33700c20e840b2836e877f13144c943b797220f621d9c56d0ad6131441543a3898a26621c3c51712c611e438e4239847211c423f86e885eb15ac02f411380c61de417a89c90a2a044a143c503050d0e062b28d7c86f31d0c255880a86e7) (ReplayFast.packedGroup 6 0x157405a414b883206aa0a0c56f05dd04962b58a2a8017022c0054121894a3522086c55905950426253838c81ef0b1414f40f59aae0a82073c40505ae039a074c3610735039e20288c281bf0eac1fc40dd862a0306025834e817b0cf466f82a3087209f205dc361082a30ca052c0671921025e19482b680ff0a7400a407b883a0daa036c4e50065019e19e832d03f2018e10083c4801b00346b8806d00ce018c67b81631a2e025a031c001001a029403180470175018e052800100c6003403680670aea2e9403f858b0a6602f43b486690c5201ec1128c6305920a8a03dc063001a029406a84eb010a01ea05ec7b905b61e9203dc06300ce0034036807f174a162c299800101aa2724275828f017a338c03d8041005501ee4e484eb022601ea05ec9c90646059c317866f07e502960338145012f0a9c39a82e30f4d01fe06a89c90676294c25b8579044a00540fc829d06be16341cd8c071af501b60068d7100d901ee1af83ad064101b6033806d174a16ec2c987ce80db112439982df0e6d013e0fa84b9122a03940db40418af2156c62180e6801b013c1a9800d0082000428e806700c602e436e806d008e206c23c8bb50cce18c403d8281104901b636e85750e8e0b743ed806d104a2d44334862901be206c13385a080db1b74000851d06c203a440d80f508f22ed43348629086210dc20683231866347c68a801903450106000800d009e147403380630fda0b7c17082d90e8e12e4036810703de06d40bb807b104a326c0b68aed018601fc40d845f037e2ed431d86690c521f6c4a28097174a010464b880e812f21fc64b80bc80ff2cf40e083910a2501ee263800c80db019c02787ed05c21d1c000800d0a3a15d402382c30dba206c23c8bb50cd218a4036882509ba363a036c001001a013c28e806700c61fb41708747008e206c36e8479176a19a41a980f7012e2e92027c06d0a2a0034033857500c600043e3856500f61f5c060804f01721b64023881708f22ed433486670c52180c31880a503ea12e426182ed1051013e0008aed012e0374083807f03de013c1c1817f04de049206ec8230002011c161817b0b02205c1508669081e2ad204bcaed0442048c084809681831454006806d0972019c03187b105be1fa40fa857b06ea14fa03dc0010a2a1f1c2b2806d001a019c031855d05b20b6c3f487b101721b64023881708f22ed433486670c6201ec052c281104501ee3e383610182130c414406d8a2a0034033810d0aca1d0c17087e901721b6403688170eca0482036c515001a019c3a182e10fd20b743eb82e304ce1ec2006c00d06a60434006c00d00da052c67b800d00da03740a5856500ce15d40318001014a20d441f87ed05b21f6c091810715da08741108141021201ec40d8825176a103c0df86690c76191c326816507aa19d4416880f064605c20b2c94503ae13620a5c06702961d1c16e83010fb5052e3f682e10e8d037603689a1001a019c2ba806300020374473814b0f3a041c5d28123054608840a0810900f620941ab82d504d206cc0eb83168297000417182e110fe243413082c10542096c07f811306d5037616c82dd121a33dc3ce406d8a2a0034033857500c6000441880dd020e33dc3f4806d05b21f5c09182a3044204244118345166e19a433786290c0619240a08817081e2e04191814b105212cc0c280850962153a0a5c17109ae202a0a0c201177504261b082e703e6327206ec5150e860b7417087d706021fa2006c06700c60d9c06e86dd106a11fc2d686670cde18c43248109104a2e84416800d02821f6a006c11d0b5a199c2f6847f001905065e68c570e8d0426031806701ba1b7441a847f0b5a19a407b8001028204243a341418dba16b4337864908fe2f3207bc361000215942ae87db05b60b743da87470362206c06084cb1059030631480c081bb019c03183670a2a20c436c82170b5a199c33786310c9203744118ba1105203dc3eb8bcd18ae1d0a07bc11d0b5a199c2f6800d8aca15d414d830b055e0ba400640dd8a2a1b64418821700ce018c00080dd0fae03dc3a18109974a048c69f834d012f0b0c57682a10442025a07bc5ad0cde19245e640dd86c2145436c85ad0cd2000416d82dd0f621d0c0d8881701ba132c41440dd800218a42b2855d018333f420880f1046a0a8c273822118e500365da866f0c92199c3188b9b09b2113c06081d9001902965d28474812f05f4242406d974a07da033c00100da025c084806301ba019c0a580a51392131c3e087bf10da1f0a04bc0dd012e018c033814b014a01b4000855d0f821f143e484a11ae203dc2b58663174a1e9467b85e10f721eec0a08aec812f00040368097021315ac3e440978002018c033806d02960294084809702ca27243e087bf094e131c20041658f8211e43644109800201b406e814b1ae205942b7856b02122e94445416580020374036814b00c6272411c8067014a15743e28b3f0f7d037606e814b80da019c086c51500021f1a074c4b5035101b6033851500da05a4074899302a2019c28a80e90ad601b41df899f02d2264c25785510aca018c0008727035211fc2d689870cce047466b40e980da05a4074806302ca15940338515021e01841e9810d02962fda086c0e902d201b4086816500ce14541a2410d821a018a074c16502d201b4033851500c6))) (q (q (ReplayFast.packedGroup 6 0x97608e80090259082e237820a84b700dc28340df81be0c7c1fc42098462361c33b406983422d241048068834b12e40d2406d8ac2076438a4065897201b464684c900c9081610481ad0ac221c20ecc56112d625ec0ec8943074a26c2093c9af12ba22f44c788870f46049c4ce83bb11dd06966968205034909464bb8473134508f62b7856b11d908e637c89c4846b1bd439886e70de21bf46c6872e84630b8416c8760843f0fc4118420d9346265c4c5872b0c6a22da104c5771692182c0d6885305ca21220e9c1d3032100de18a803683fb0e7406d414d882e12bc08a8208828f051c42d81470299076e4d589ad0e5625dc4c5879f121e149423082e103b507ce19681f883db0e1c48141cd851216120d0c1cd0341029608b80a483d7016404c81cf815a06520e6c2db05be23220e0c97d093626720d0c85305b2216a0cfc97b03d623620cec66304162864328842a80e701cc1d4417589e2144a0a6c2e10ea5039e216845f01cd051e17182df0ed504f6297852d12ad029610080a4825b2a5c18440cf819e269c4c784670e6104762b6856f11c1040e1af8315084a144a07dc3f70e6103e6204827281eb1e8c4be899d11de1cc422e89a6819f1e8c4c78731117a23bc219899c81970a7c110819e812b009c0d04079839a0ad2027c147041a1d82016c04f054200b404a804900f2036a04ac04f053d01960ca85f8809f02540278064819308a409e4095812a036c01680cb012a036c032802d054631845ca8111038225ba04ac0db005a01fc151806501b604040964065858200b404a80cf019203d406d8b9d068602a403240f587920f1a067c09501b613ac6c24095805a036c04a80cb012a036c160802d19e613ec1518ce51a85032e27e82ac812b00b406d807f18c5020e0f9884080ff08ac03cc22500cb13ac01a402d805a006c03281070aa50196032802d00360a945be82ff03da32b2032c02d00360b0403c81f1019e0c12016c01b005a013e5b480da805b02bc00d802d009e066c03f804d01f6097c27f8d31023a2e5409d800d0806019203fc01b005a0a8c027819b022230da027c07f068e307408a8c61088a10fa016c0db0206036c00d8bf101f6097c0278c7501ea03dc013802d012a03e4006806581061c22027c0db00362da400d80db019608ac1148bf101f6097c0a6804f0c661b3c032800d0105032e28282a309de13b4011404f8806101c0658915009e04b6088829d0259053600d80f90d0e0d946b88c63004e00b46b6829d122a0252081cd4d0452029a07dc2c103da05d2041c92b113e020c18e40f9839e0df41c289f4810724ec48e83f1126901fe25e84bf068d016e0fe86de8037067410f823500fe03ec5dc80f90576067415180db0876009409d801b15fe0d0404d87fd0106016c262838907860534169810311a2227c3bb892b123a21940a383ba829b05340a98d5d09c9020e00687090eee24ac48e88650106110c50f4235833a087c012801b025a036a10fc22501b5067606d80fb043e067402682010afd067607d8cdf033a036a03fc00d00fd087e07d821f19be036c15181170259088e0fc82a2843f03e407d829d043e08ac06d407f80fe210210fc2010881083e120817914fd03e614f80fb01f2087c06d405b841e016a07cc0fb0542045c06d822501f1087e112833503ed085e0828096841f2eb411141d58dbe1b7428a86d8839f2ce41c589ec830f012c0ea40fb81f60034420411d8692100c18783a8803b009c00e811881f700340e74095834e100a03fc1cf00fe2ee436f846b104d01fe0e7820f096a025407d811d00fd05c62ac8186823b0fac5dc82bb0ad60c8c10b8cdf0276036c1a081710dbe209c3a487cd0f6e204408e89b30d19085e25a80db09fe15ea07dc1cf041e12d404a80fb00fd014e36f88270f9a014c408407f81b612dc112822b00fd03ee1498bb9042e0ea204ac20f096a025407d8365071e106421e40fb9772087c34384b50af6036c27f829e812b2ee410f80fb052602541c5837d13c1083e5dc820f0447088c23e84630e3d088e392846b1309087e2a980770549083e5dc82170386083a10bc55300ee0a8a107c6870752100c1e68c2c83ef07e415041cf8392097c0e7880083b3259408e88aa839f210c0e7821f057613146ad881d06da06bc27b83ad03b207dc0fec7cd023a209a0fbcabb03e720441d2882e83b3149438f870b0e420fbc19289e7074a31720e7c1cf103a209c15d87490dbe19ec3e641cf84a207cc0ec830301a6073c0fe41d9962e07642a28b2c83e71cc44c780af01ea34cc45e41eb848221c20ecc4d5137e0c1a0e6c29f054201245c141c98582087a04ac9e5070a2ca200acd05068212ec29c8a3907c2011400a8223012a032c1d88b9c823f043c08f41c5865e156a0e0c32f19e9027e0f78107036a326c04f403b83de12e40838383007606d20dfc10f0c49050e0bc8142837703fc0d341b189d6021201dc03b1a7101761a0805c834f00b4117827e813f07bc08384b9034e06ea033c09f00ce06ae11082a2834f05b431281af007505ee114833b02f5068e024836883430d8c6194185844a2bb200fc01f01e505fe26780b0827b14ec65582cc80cb04f464d8d57015a0734032417b99be00440aa41718a7634f457f858682d30b6417b4167862607120b2c0271a4d00b6276802c816b) (ReplayFast.packedGroup 6 0x23e0168115097a30ec29f83e7017a0cf4196827a80eb0114630404f826e337a023cbb9008d00960028025020e003403a84bf009e024c64b81b903ae05dc04f87ee809f01d40028025009e01a4006811d0906068404780b5001219dc5f587cd0fba1fbc3db8ced1081023e08384bf19d6343c0a582a3026e01640478c1306522bf203ac005004a013c034800d00ea02d408e88430fba1fbc408881d106e20f416c832701061d4203ac095001a0014012804f00d2041c5de84bd07ce0c8c4218811106e20bc41380751081025600687ef000a0094006804f00d22b3c08e8095108501a608384b903de0e0c0da85910546308c09b404f801a1fbc0028025001a066c02789c9035e041c31284bf1106002408e81cd0ac201a40eb81e5036a16a40e8816c813f1f343ee82d908ad02563e687dd107a053c3db404f801a1fbc0278005004a041c312800d012a2b3c08e88430f9a1f7440e87b705ca15845b8409583360012027c005004a12e4263809e804b0ee4002800d05860dec012804f016a0254004805d014a107c06540a584ce08d441b87ef03c201a202ec00d00b90256002800d004a013c1bd8b5d098e00340e081cd04ce0ee40d080b5058613740d6404f800a0b0c0d7804e804b00141bd800d07720b0c6978025012a019406587ef016a256c11a806903c220da04ac025000a34c429f82c30196019627881130ab50096002800d05860094027c0f700ba081c04a4025800a00341bd895b077212e469884c71ab62e1c1d681cd046a346c0ec80f1020204440d08d2f0c1a04b430281ed08ee01940eb8204800b013c0e48005009e00b42638025182a01b62658051801a1d243ee881d106e1b7c23988370dbe20bc0ee85c4804b013c0028051004a02d426381c907a6003426580f5103a20dc36f847302421b7a033c0c118da0a8a012c005009e00b41b08051177206a405d825f099e15e40128137049e0a4413a80c5010d0146027802d000a0a3c112805102c60dc2028c02d082a320c08b81050389013e028804f001a244a027c0510ebe001400688bd11de1e8c02789a702f605e4265899c80a3019c0068051000a099c11e8231009e1f7403680b5001e15dc2fe84cb017101b660a80da80cf00343f78005001a01442638231047a1f7409e87cd0e9220f441b82e508a50146006823d09d608c43a488410a4a01b44e48801009e019c41b822900a2189425282eb064603c4105881c80db003442085250e9208f42758231000a2044255804f00ce20dc155880119ca0f0440e4067852a1edc41b87cd0fba1d242c487ef0a620b9425281df13720be2027c4c7000b003406a800d00ce001400780cf1ae2013a002c04f00da001202ec1690dbd0016033800d009e017400280a5009e0034033805d156e35c4067c267013500166b8800480bb019c0068ab7009e006c13380d90ae208c45dc83591082033c06f82dd00ba1e6c3c787811a221b1206fc76111ba239447086f511a60e940a440d9801a013c00d826700ce1f7406c80df1772054206fc55f023a2adc2bb85fd01731f3405c874880bb01744c840d9841a268c3cf88b7132e2ee40bc817b121d019e262800d00ce03563ee80a585ba1d22033c067009e2d746b880b5001a1f7452a88410e9220bc15f881080cf013c00d84b501b6046c033810f014a0b0c01481be81731fbc0a1882e81530d440f98c8680db0d6406f8c86809f036405c800d009e220c007819900da02a404dc0b5047a21043e687dd104e207441e84e90536197a036c0b9001a013c44180d914aa01b405a80050e920504417406d8332074c0068883047a013c05c802d01b213ac4e480d5024e026c2ad8113075e2e2421382a101d60b04019806d170a00843cd8b3f0f0102a601684eb01aa156c042813f015102e60cc84c5001a02e41258d5b03a61edc42087dd0e92016c107882e8153058c054419981b20974104414d8d7224e4468811f84822c0a06cc00d0332047c0168bb901b205340a8c2690dbd047e0cc800d023e054411a8169906e1f343ee882702d21fba08fc199001a0a040878243023e018603080da850308d4134c837104e119c1404199896a066412ec00d049613140e981f7852a1edc42087dd0e921624417824102f22b120a6ccd9190e053429f83a704d1066608d802c82af20dc413883d10861b7c2af84670241001608e80b50f061d8447088dd11d2239446c88ef08b614b40ab825d163a066400241bf853e08840fb405d8f2a1c841bb805d129505ee0ef8456803705ec0df822900360b0c14f4121906e20443ee874900bb0fc4090401580ba0052149c0e1106e20443ee883d1a8e2072144c1ff0d9a016c546420d841a265c47481790f3d0a0614086de850f0d74410846d0dad0a0655b82808487013c14340e181c220dc413845b10390826006824310821fbc3db800f0a560822143c7b7105e1d2424f882f10821d2441387cd0fba0eec4084209908220743e687dd048215841044281905e209c3e6874908661f7213fc201087d098615483da82eb0c6c0ba425f99be02ea118c2310ed60b7446441c1839a070424d88b111c2098448341ad8aee04b4305825f0dc611dc48181ad07f6075c1b7426f8ace103c274839284d3105c6438ac303f1099e34985270d79098643b8d8d1335073646c88ab11fe21c44be819f0399)) (q (ReplayFast.packedGroup 6 0x1ccc3d786c7051a1eda021c0ad09a100b60008156802700340474011801a07da004c00500120b4c0fd859703ce0ae2004c2a30422093a002c00505a200240088013000a0c045768211005a048c20f82e680270014168802d002200140048013022209140af802306360404619402d80222e940024013801200140088d2d05420a8c161802d098e0b44169833f042206040bf8355069a2cd45bb8cb31b4611441cc40118012132c00282d10022001400484cf013900460088013000a0a8c1138625048a002420f80350056156409580299822036a008c00505420024161802d05a6133c4e58b4f18210026002801118ae34b42688005002200240238c5703ea12e4180800d00b90046002800900520514198801116ba0b4419882a304c62e141824029800a00241688013005209ac13180430609009e1438026808715ec169804300a6122c260405389be15ea021cd75192633642684029800a0a8c00482d1002609141698c9b060200b4008818901520ff4021804b09220a44182823f001a014a008c01105a5009e36f882708ce20da009c1450009004669f8152801300140048c570026001400882270012088403e836b004e0ce200dcbd904ee023414c401385460024014800d025203c4262800f108215ac00d4011800a345c004802900260a8c262800d028e120c078800f0021004e01480050012004c09440399082204441e881d104e194c01c401380263482014c0290456002411281b080bf204442187490fde20dc2c4821e80530a7c15182c301fe042c1978d6f00510126442887505ea21c2014c2a300ce0a8c00681470012131407881290ef2219c008c8410ad60042004c009000a00a469684d080530014004833f000a002425c8aed0052048c1108c2304b201940154029800a00240248aed0052044469040298052002202ec0a50f990126002800915da08a45d2403b96ae20443db881d108620bc3f7883701c20b7c2b0856d167d00a6150803b0585006e420883d103a1d243f7882701c2149c170805e8023207441380e100bd0026002805d0012006c014853d1b0200345c78b5b0022018a014c01b000a017401482d08037017400d804880cf0a7c0dd82c280bb0014004805d0a7a2d6c033406380c61fba033cd3f09a1018e55b80e110861d2441e883705c2112a004c00500d2018c16889d300ce0024037c1750465002600282d100d2019c135800880cf001403480631b020b444e9829f058603fc085802b06521432008c011042d006e29d822909d6006c621825a80c7001403486250546089c110823705420b0c031806701b601bc1af802b02de30f2037c0db058605c42898329016602c4037839c80c70a8c11082270402025c059806309a1019e60c8067062609f2034c00500ba0b4402480298346001414f8129058603fc08583290ab62e240148d02809300140248129187e340a02ec2a31a2e0012024c005044a340a012c299010d002600682d305860a846ab829f00920ff46498288800b00242658005004a002402e810719ee01a404a8c970912007a034c005001201740068075048e020c034828b011d020e00484eb027e156a02ec005004a00242598b7f000a0094004805d0132170409b802d02e6020c2668213076a0a0c1aa83a081330014004805d004a0a8c0be855b01071334247826480eb2bb40024025804a132c0044025800a009467b800900ea020c04a80db01320884113807d00560ca41af8c02813300140128cf715d9025625980270306032c0ae80fc810700140128cf700ea041c312407580ea020c04a800d12a206845ab809a812b01d40068083000a0614126808f852a210407087b70fba162408f408380120014188802480b70584063402f8966060c01740258012132c012805b000a0024259816500ba00b404180750066003411e89510fba1f34408883d104e2074420829b064e09ba045c221044e021202ec07500b9020e08a83e7067a0cb40d5802a80eb1314004405b800a00242598b87004b00242658009000a0094027c4b31a51009600680050336002425980990fba1b7c3db882700b6207442084610482092c54f4009800a009467b800d023a0094002804f16d22dac4418075013e002405a808b0fba023c42084e90105023e39589a3116e265c440898b05b62ff45d0408b82fe2e8c0f8808b07ba04040f240838f6e0b6c120812480eb132404a404f800a009405c804f001a0324047811d0fba207403a8841102220bc2088acf064e0e9404180fb085e02dc316865513ae0b1c5174083864e20dc36f84730c36199203ac81d0e56268c4cb8957135626b41288cfe809f020c00280250172013c00680748107003400280250172013c275855b081a020c050886b10f621dc44286e1074a27a2041c025001a02e4002804f159e1f7440e808310820b6c2b0851e8133326c017813a80eb2b3c08e87dd1022207441b86df105e1edc41e847308220b6c517404f822a12f40cd804f00b201d4056819505e101d603a80988173001405c84c9052d02e601280051a62148c02384c7097207d400680b9111e228c45588b1109222bc12a82db117609041d283e907ea18f432080f10caa17f40da852102ee155205cc005001a00940fa84b9098e011c052c81d0dbe20bc1de8826813f00140128c8f00590256132815b0161) (q (ReplayFast.packedGroup 6 0x2192006c9c90a72066c25f85ab002a08bc007840b063e0f62004c00909960014003801d001a002400981151ae20f4c07880af00020a4c3f74013800e0a8c045822702ca0ca2004c009000e005c0be8005001a35c420f80230476004a00bc005001a00246b8841f0546089c110802b084204cc0144009801a001c00482290442005c0be80210045005e00e8005000e006c00680090452009c06d82a10442089c11480af0b56093c00b80ad00e203e200bc2291832089c0588089002e15e4665806312fe09ca00bcba90e0a03b40b58016804f0034110822704520ca401580218206036a00dc00d001208841138007022a12f413f4009800a003400385ab053e31841518101022205f41b580370156109c0aa831b049e00240fe400d800a001c006802f009e00466558c5109d6004409f821a801b00340108019800e0064080842100360a8a010c005001a107c0038021004b05f4011823b0026107c117821a8043003400382a309b6107c1ee802118da009402281b3099e0bf401f80e901b5009600682a309b60ca46098013928e036a006c0070042004c080811106d6103405580f1000a029c14a801d000e00842d58033127a093c1dc8867001a06842c48309033e2c0a009c005000e16ac15180130032006c0768541000e0a8c00c801b026e13ac0208021003a0094288819718f90096002801d00fa1342009c0070546008400983ff18da109c06d83b5002f30f41ce4013800e0a8c0098579002e008608a84bd18c2066c09b8012803b001400385ab097234c400e82d305a2131c2a68181042a144409c812303c62d745c3809701ba07f40d28552803b001c00e84c9098a0a5a00ec01d0992001c6958025026e00842628194804b131400384c90546040400e8d2b07be00865d380b0803b001c698853b09d606bc6558041098a0f7c0f48031010100560ca8ba88027016c02c804503d5001e0028007057a062c00280070026107c2708007002600145ac812f04760af400e8015017e08b200ec005000e004c628810d0199004e0028007002a004c00e84f90442089c07f8528803b00540028007003a08ec01083ff0509008600a801d000a08ec009822b036100760028007057a0aca009c015000a001c00984f90452043c07f801d0186008403581fc804309e40e1401d800a01bc27c4013800a001c15e8c4b032205640098b6300a5004e00a80070026043c085801b02ea2e2200dcc511841005e275800f0a01005600280cd000d004e00284f9000d00461978084801f13f401b4007801e0b4c003801101ca34fc265818e80230014007800705a20a8c10880110572107c1248227061a00ac2878d4080230b4c26589c2801f00440028007001e004c263806c802708ec20f81f8801f001c265801300a20014008800719ca0a8c267800f044e0a84158805709960642008c005000e005c00882270442107c00a4011802e001c00d8247026e001405384cb0326004200dc01700fe001a007c5bd082a308408b800e802f001c2658017000e131c0284017800e3394279841f0445005629a802a8027131c003400f809a3202003c005000e003c13682d300aa0ae411d81f9056a0a741688249004a0394015804b007a354406d400f800e00140078021000a353400a80170d76004c29e801a8027001400780170d76353400984c5000e003c00b801d0059005e00a8005000e003c0de824f002e14f413b80910b2a046200bc005000e003c0de824f1a9a0a5400b8046802b001c007801d004e005401283d3007200340ab4015804e00146a6800f000e03c405182951ae62d8c4338015004e001c007801d00731314016cb8903cd009e00280070572038c6d040258a7613ac0c38506802f001400384c9002e0ae200ac0330029008614e8078802b1de412b800d0091003e0028007022e041419482b70476368415c4009983e30c4138400780120b440028d4f000e009429e8b5b03fe0a8c11082270012018c1508625001e0804019802d0ab203ac1588513063600aa003c025001200146a7805d000e0184009400780ba003c0128015000a353c151822b139201dc37c81ff004e03b407582390d82008400381c300e600043844027834e00960028025054608743128027007600cc01c403b804a0f940074027800a0094151821d0c4a003c6a784c507ca0192012c03b000a353c012805d03fe00cc151877b07fe04dc63680db004e0084622818d015a102415c80c30741009e0068748804b00146a7805f004e009202fc05f0077003c151813f00ba019c0028d4f001a00ea033c00f0836106411782a280bf14fc64940258002017a007c009054601d4012853d00c631442ad806905460094614800518a22b0c64e80671a9e08741918033016a000440e8231001e099c11e819d03b501f609882b880eb314456182a3045a00fc026855b00d3036c285839c80cf13142648b5d076208b4022804d04c1011e01981ff0d9a011c5698add04a62b82016c9c503a90096628800507a600b40028c5105460024012821d1a9e1314032c3b900720194033800110822074084881080cf039c118406588b2076a02ec0050012353c262805c804b32745618d4f088210fc026834b0af208b40318c3d079e0e7c01280d704e9018e60f80628073000401c4063972609d202ec1d300a700040fb40478f5a) (ReplayFast.packedGroup 4 0xa001c2d5801d00020b4c1688181174a048c12282f3065200d418d83150aae35c40fe80c30b56071c62b82a300863022000c007001212fc00280af0002024c005810102220dac006801f01e6000c0db829900f6073a006c1010442008c1aa831f0f21000e04984bf003e03cc0db897f07c6000c2498166801700240038001012614f400280af097e00742d582a3192e06e411081cb0406002c06980ed04323372000c007000a000420f8019004a000400c8005015e001c00484bf003a16ac15184db0996016400a8045026a0032000c005000e00040078101022214a41b5823b05660a741258598801f001400480070b560a8c0078c1f180e0792007c005000e16ac0048001003a02bc15184bf06fe03bc00880db001e01ac6a8400f800a001c2d58009003a02bc25f837f0571000600380090002040408a811106d602ac00781a70459003e002800700020454080811106d62e2418f817d006e00242d5829f001e307c60480d107b5003e003800900020404088811506d605f40078b89063600dc0fe400f8a72096a000c005015e001c00484bf003a16ac151837f000204dc02c8045001b304c15c4001800e00142d5801d001212fc05782a3052a066c62889c9044a01dc00680ed16aa06e434181c304920ea40008589029a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19739 : (runProg 6 (evenMask 217) (s19739,get4 s19739 0) p19739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h69 h84 h89 h90 h94 h95 h108 h115 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u51 := (R u115 Z2613 115)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u115 Z3055 115) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u124 := (R (R (R (R (R Z3118 u108 108) u116 116) u122 122) u123 123) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u47 := (R u111 Z2401 111)
  have u55 := (R u119 Z2825 119)
  have u120 := (R u127 (R u119 (R u115 Z2856 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2862 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2869 115) 119) 127)
  have good : Claims4 f s19739 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5136 u20 20) u84 84) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z808,Z6889,Z808,Z808⟩,Z2074,Z3613⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5301 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z7177,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2262,Z3878⟩,⟨⟨(R u90 Z472 90),(R Z5622 u120 120),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z7637,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,(R (R Z2607 u116 116) u122 122),Z4840⟩,⟨⟨Z631,(R Z5794 u124 124),Z631,Z631⟩,(R u52 Z1832 52),Z3337,(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5158 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z895 90),Z6920,(R u90 Z895 90),(R u90 Z895 90)⟩,(R u121 Z2125 121),Z3691⟩,⟨⟨(R u7 Z306 7),(R Z5461 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z7241,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,(R u62 Z2360 62),(R (R Z4142 u20 20) u84 84)⟩,⟨⟨Z515,Z5665,Z515,Z515⟩,⟨Z1706,Z7712,Z1706,Z1706⟩,Z2744,(R Z4881 u124 124)⟩,⟨⟨Z658,(R Z5840 u120 120),Z658,Z658⟩,(R (R Z1870 u108 108) u116 116),Z3385,(R (R Z5051 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5188 u20 20) u84 84) u117 117) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,Z7016,Z1032,Z1032⟩,(R (R Z2186 u108 108) u122 122),Z3741⟩,⟨⟨(R u7 Z343 7),Z5511,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1432 90),Z7302,(R u90 Z1432 90),(R u90 Z1432 90)⟩,Z2396,(R (R Z4733 u20 20) u84 84)⟩,⟨⟨Z546,(R Z5714 u120 120),Z546,Z546⟩,Z1755,(R u52 Z2890 52),(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z6738 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1950,Z3446,(R (R Z5092 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5254 u117 117),Z141,Z141⟩,⟨Z1102,(R Z7078 u108 108),Z1102,Z1102⟩,Z2246,Z3835⟩,⟨⟨(R u1 Z398 1),(R Z5564 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1516 62),(R Z7440 u108 108),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u111 Z2489 111),Z4774⟩,⟨⟨Z578,Z5755,Z578,Z578⟩,(R u115 Z1799 115),(R u62 (R u57 Z2971 57) 62),(R Z4977 u124 124)⟩,⟨⟨Z777,(R Z6840 u28 28),Z777,Z777⟩,Z1975,Z3531,(R (R Z5116 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5141 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),Z6893,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2080 u103 103) u120 120),Z3618⟩,⟨⟨Z287,Z5419,Z287,Z287⟩,⟨Z1197,Z7190,Z1197,Z1197⟩,Z2320,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨Z479,(R Z5635 u120 120),Z479,Z479⟩,⟨Z1659,(R (R Z7656 u95 95) u108 108),Z1659,Z1659⟩,(R (R Z2612 u116 116) u122 122),(R Z4847 u124 124)⟩,⟨⟨Z641,(R Z5804 u120 120),Z641,Z641⟩,Z1836,Z3352,(R Z5018 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5166 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 Z908 90),(R Z6928 u108 108),(R u90 Z908 90),(R u90 Z908 90)⟩,Z2136,Z3708⟩,⟨⟨(R u7 Z317 7),(R Z5470 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,(R Z7258 u95 95),Z1358,Z1358⟩,(R u62 Z2367 62),(R (R Z4162 u20 20) u84 84)⟩,⟨⟨Z520,Z5673,Z520,Z520⟩,⟨Z1735,(R Z7743 u28 28),Z1735,Z1735⟩,(R u62 Z2780 62),(R Z4891 u120 120)⟩,⟨⟨Z677,(R (R Z5857 u117 117) u120 120),Z677,Z677⟩,(R (R Z1919 u69 69) u103 103),Z3412,(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5220 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z7042,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,Z2198,Z3762⟩,⟨⟨(R u71 Z363 71),(R Z5519 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,Z7347,Z1461,Z1461⟩,(R u127 (R u111 Z2437 111) 127),(R (R Z4753 u20 20) u84 84)⟩,⟨⟨Z551,(R Z5729 u120 120),Z551,Z551⟩,Z1760,(R u57 Z2938 57),(R (R (R Z4919 u20 20) u84 84) u124 124)⟩,⟨⟨(R u7 Z722 7),Z6757,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1956,Z3458,(R (R (R Z5098 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5265 u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1108,(R Z7119 u95 95),Z1108,Z1108⟩,Z2250,Z3859⟩,⟨⟨(R u65 Z424 65),(R Z5575 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1564,Z7468,Z1564,Z1564⟩,(R u57 Z2512 57),Z4803⟩,⟨⟨Z586,(R Z5765 u120 120),Z586,Z586⟩,Z1819,(R (R Z3094 u28 28) u64 64),(R Z4988 u120 120)⟩,⟨⟨Z788,(R Z6849 u95 95),Z788,Z788⟩,(R u7 Z1990 7),Z3550,(R (R Z5121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5146 u20 20) u84 84) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z6897 u108 108),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2089 57),Z3642⟩,⟨⟨Z292,(R Z5440 u120 120),Z292,Z292⟩,⟨Z1222,Z7195,Z1222,Z1222⟩,(R u111 Z2336 111),Z4022⟩,⟨⟨(R u90 Z483 90),(R (R Z5647 u117 117) u120 120),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1692 65),(R Z7669 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u119 (R u115 Z2658 115) 119),Z4862⟩,⟨⟨(R Z649 u69 69),(R Z5821 u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1848,Z3359,Z5029⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5172 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z928,(R Z6955 u108 108),Z928,Z928⟩,Z2159,Z3716⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103),(R Z5486 u124 124),(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103),(R (R (R u71 (R Z333 u69 69) 71) u87 87) u103 103)⟩,⟨Z1375,Z7265,Z1375,Z1375⟩,(R u126 Z2382 126),Z4474⟩,⟨⟨Z531,(R Z5689 u117 117),Z531,Z531⟩,⟨Z1743,(R (R Z7783 u95 95) u108 108),Z1743,Z1743⟩,(R u62 Z2787 62),(R (R Z4901 u120 120) u124 124)⟩,⟨⟨Z693,Z6209,Z693,Z693⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),Z3424,(R (R Z5067 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5232 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z7048,Z1076,Z1076⟩,(R u111 Z2226 111),Z3780⟩,⟨⟨(R u71 Z367 71),(R Z5530 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R Z7384 u108 108),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125)⟩,(R u111 (R Z2449 u103 103) 111),(R (R Z4758 u20 20) u84 84)⟩,⟨⟨Z559,(R Z5736 u124 124),Z559,Z559⟩,Z1764,(R u57 Z2943 57),(R Z4934 u120 120)⟩,⟨⟨(R u71 Z742 71),Z6786,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1965,Z3489,(R (R Z5103 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5275 u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1123 u94 94),Z7152,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2254,Z3864⟩,⟨⟨Z440,Z5588,Z440,Z440⟩,⟨Z1606,(R Z7475 u108 108),Z1606,Z1606⟩,(R u121 (R u115 Z2547 115) 121),(R Z4811 u124 124)⟩,⟨⟨(R Z596 u108 108),(R Z5771 u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,(R u52 Z1824 52),(R u62 Z3190 62),Z4994⟩,⟨⟨Z798,(R Z6865 u108 108),Z798,Z798⟩,Z2044,Z3579,(R (R Z5127 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z6910,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2117 121),Z3651⟩,⟨⟨(R Z296 u69 69),Z5447,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z7223 u108 108),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,(R u62 Z2351 62),(R (R Z4130 u20 20) u84 84)⟩,⟨⟨Z488,Z5656,Z488,Z488⟩,⟨(R u65 Z1700 65),(R Z7698 u95 95),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u52 Z2680 52),Z4869⟩,⟨⟨Z653,(R (R Z5832 u117 117) u120 120),Z653,Z653⟩,(R Z1866 u108 108),Z3376,(R Z5039 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z943 u51 51),(R Z6988 u108 108),(R Z943 u51 51),(R Z943 u51 51)⟩,Z2171,Z3735⟩,⟨⟨(R u7 Z339 7),(R (R Z5503 u117 117) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1393 u89 89) u95 95) u123 123),Z7278,(R (R (R Z1393 u89 89) u95 95) u123 123),(R (R (R Z1393 u89 89) u95 95) u123 123)⟩,(R u126 Z2390 126),(R Z4582 u124 124)⟩,⟨⟨Z541,(R (R Z5703 u117 117) u124 124),Z541,Z541⟩,⟨Z1750,(R Z7808 u108 108),Z1750,Z1750⟩,(R u126 Z2815 126),(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R Z703 u94 94),(R Z6497 u95 95),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1931,Z3430,(R (R Z5088 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5244 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R Z7064 u108 108),Z1088,Z1088⟩,(R (R Z2239 u108 108) u123 123),Z3823⟩,⟨⟨Z386,(R Z5549 u124 124),Z386,Z386⟩,⟨(R u62 Z1504 62),(R Z7424 u28 28),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R (R Z2477 u47 47) u64 64),(R (R Z4762 u20 20) u84 84)⟩,⟨⟨Z573,(R (R Z5747 u117 117) u120 120),Z573,Z573⟩,(R Z1788 u51 51),(R u121 Z2961 121),Z4966⟩,⟨⟨Z765,Z6811,Z765,Z765⟩,Z1971,Z3505,(R (R (R Z5111 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z5295 u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1128 u94 94),(R Z7159 u108 108),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2258,Z3874⟩,⟨⟨(R Z461 u26 26),Z5608,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1630 u64 64),Z7547,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2585,Z4829⟩,⟨⟨Z609,(R (R Z5783 u117 117) u120 120),Z609,Z609⟩,(R u52 Z1828 52),(R u126 Z3207 126),Z5002⟩,⟨⟨Z803,Z6885,Z803,Z803⟩,Z2056,Z3594,(R (R Z5131 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5138 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z809,Z6890,Z809,Z809⟩,(R (R Z2077 u103 103) u120 120),Z3614⟩,⟨⟨Z267,(R (R Z5307 u117 117) u120 120),Z267,Z267⟩,⟨(R u7 Z1143 7),(R Z7179 u95 95),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2295,Z3879⟩,⟨⟨Z473,(R Z5623 u124 124),Z473,Z473⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z7639 u108 108),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,(R (R Z2608 u116 116) u122 122),Z4841⟩,⟨⟨Z632,(R Z5799 u120 120),Z632,Z632⟩,Z1833,Z3339,Z5013⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5159 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z6921,Z897,Z897⟩,(R u121 Z2126 121),Z3694⟩,⟨⟨(R u7 Z314 7),(R Z5462 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z7243,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,(R u62 Z2362 62),(R (R Z4150 u20 20) u84 84)⟩,⟨⟨Z517,(R Z5668 u117 117),Z517,Z517⟩,⟨Z1712,Z7713,Z1712,Z1712⟩,Z2772,(R Z4886 u120 120)⟩,⟨⟨Z663,(R Z5841 u124 124),Z663,Z663⟩,Z1871,Z3386,(R (R Z5054 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5190 u20 20) u84 84) u120 120) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,Z7017,Z1044,Z1044⟩,(R Z2187 u122 122),Z3756⟩,⟨⟨(R u7 Z344 7),Z5512,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1445 u84 84) u124 124),(R Z7303 u108 108),(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,(R u111 Z2428 111),Z4742⟩,⟨⟨Z547,(R Z5715 u124 124),Z547,Z547⟩,Z1757,(R u52 Z2891 52),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R u7 Z713 7),Z6741,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1951,Z3447,(R (R Z5093 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5255 u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1103,(R Z7103 u108 108),Z1103,Z1103⟩,Z2247,Z3840⟩,⟨⟨(R u65 Z415 65),(R Z5569 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1520 62),(R (R Z7449 u28 28) u108 108),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2495,Z4775⟩,⟨⟨Z580,(R Z5758 u120 120),Z580,Z580⟩,(R u115 Z1805 115),(R u57 Z3021 57),Z4979⟩,⟨⟨Z779,(R Z6841 u28 28),Z779,Z779⟩,Z1976,Z3534,(R (R Z5117 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5142 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),Z6894,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2081 u103 103) u120 120),Z3619⟩,⟨⟨Z288,(R Z5427 u117 117),Z288,Z288⟩,⟨(R Z1203 u20 20),Z7191,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u111 Z2325 111),Z4006⟩,⟨⟨(R u90 Z480 90),(R Z5636 u124 124),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u1 Z1663 1),(R Z7663 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u119 (R u115 Z2651 115) 119),(R Z4857 u124 124)⟩,⟨⟨Z644,(R Z5805 u124 124),Z644,Z644⟩,(R u52 Z1837 52),Z3353,(R Z5019 u124 124)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z5168 u20 20) u84 84) u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u90 Z910 90),(R Z6937 u95 95),(R u90 Z910 90),(R u90 Z910 90)⟩,Z2145,Z3710⟩,⟨⟨(R u71 Z319 71),(R Z5471 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),(R Z7259 u95 95),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u62 Z2368 62),(R (R Z4166 u20 20) u84 84)⟩,⟨⟨Z523,(R Z5678 u124 124),Z523,Z523⟩,⟨Z1739,(R Z7749 u28 28),Z1739,Z1739⟩,(R u62 Z2781 62),(R Z4892 u124 124)⟩,⟨⟨Z679,(R (R Z5858 u117 117) u124 124),Z679,Z679⟩,(R (R (R Z1920 u69 69) u103 103) u117 117),Z3413,(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5222,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z7043 u28 28),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,(R Z2212 u47 47),Z3763⟩,⟨⟨(R u71 Z364 71),Z5522,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1469,(R (R Z7366 u95 95) u108 108),Z1469,Z1469⟩,(R u127 (R u111 Z2439 111) 127),(R (R Z4754 u20 20) u84 84)⟩,⟨⟨Z553,(R Z5730 u124 124),Z553,Z553⟩,Z1761,(R u57 Z2939 57),Z4923⟩,⟨⟨(R u71 Z733 71),(R Z6760 u108 108),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1961,Z3469,(R (R (R Z5099 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5266 u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1109,(R Z7132 u28 28),Z1109,Z1109⟩,Z2251,Z3860⟩,⟨⟨(R u65 Z428 65),(R (R Z5581 u117 117) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1574,Z7469,Z1574,Z1574⟩,(R u121 (R u115 Z2535 115) 121),Z4804⟩,⟨⟨Z589,(R Z5766 u124 124),Z589,Z589⟩,(R u52 Z1821 52),(R u62 (R u57 Z3129 57) 62),(R Z4989 u124 124)⟩,⟨⟨Z795,Z6856,Z795,Z795⟩,Z2030,Z3551,(R (R (R Z5123 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5148 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z6902,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u57 Z2095 57),Z3645⟩,⟨⟨Z293,Z5443,Z293,Z293⟩,⟨(R (R Z1229 u84 84) u87 87),Z7197,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,Z2339,(R Z4042 u124 124)⟩,⟨⟨Z484,(R (R Z5650 u120 120) u124 124),Z484,Z484⟩,⟨(R u65 Z1694 65),(R Z7674 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R u115 Z2663 115) u116 116) u123 123),(R Z4865 u120 120)⟩,⟨⟨(R Z650 u69 69),(R Z5824 u117 117),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1851,Z3372,(R Z5033 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),Z6971,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2160,Z3718⟩,⟨⟨Z334,(R Z5491 u120 120),Z334,Z334⟩,⟨(R (R (R Z1389 u89 89) u95 95) u123 123),Z7266,(R (R (R Z1389 u89 89) u95 95) u123 123),(R (R (R Z1389 u89 89) u95 95) u123 123)⟩,(R u126 Z2384 126),(R Z4546 u124 124)⟩,⟨⟨Z535,(R Z5690 u120 120),Z535,Z535⟩,⟨Z1744,(R (R Z7787 u95 95) u108 108),Z1744,Z1744⟩,(R u62 Z2789 62),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R Z699 u94 94),(R Z6217 u108 108),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1924,Z3425,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5233 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z7049 u108 108),Z1077,Z1077⟩,(R u111 Z2228 111),Z3782⟩,⟨⟨(R u71 Z368 71),(R Z5540 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R Z7407 u108 108),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125)⟩,Z2454,(R (R Z4759 u20 20) u84 84)⟩,⟨⟨Z561,(R Z5739 u117 117),Z561,Z561⟩,Z1765,(R u57 Z2945 57),(R Z4935 u124 124)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z6789 u108 108),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,Z1966,Z3498,(R (R Z5105 u20 20) u84 84)⟩⟩,⟨⟨⟨Z189,(R Z5282 u120 120),Z189,Z189⟩,⟨(R Z1124 u94 94),Z7153,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2255,Z3866⟩,⟨⟨Z447,Z5591,Z447,Z447⟩,⟨Z1614,(R Z7479 u108 108),Z1614,Z1614⟩,(R u121 (R u115 Z2548 115) 121),Z4814⟩,⟨⟨(R Z597 u108 108),(R Z5772 u124 124),(R Z597 u108 108),(R Z597 u108 108)⟩,Z1825,(R u62 Z3191 62),Z4995⟩,⟨⟨Z799,(R Z6870 u108 108),Z799,Z799⟩,Z2052,Z3589,(R (R Z5128 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z859 u89 89),Z6911,(R Z859 u89 89),(R Z859 u89 89)⟩,(R u121 Z2119 121),Z3675⟩,⟨⟨(R Z298 u69 69),(R Z5450 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 Z1248 57),Z7227,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u62 Z2354 62),(R (R Z4131 u20 20) u84 84)⟩,⟨⟨Z493,(R Z5660 u120 120),Z493,Z493⟩,⟨(R u65 Z1701 65),(R (R Z7701 u95 95) u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u52 Z2683 52),Z4870⟩,⟨⟨Z654,(R (R Z5833 u117 117) u124 124),Z654,Z654⟩,(R Z1867 u116 116),Z3378,(R Z5040 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u115 Z958 115),(R Z7002 u95 95),(R u115 Z958 115),(R u115 Z958 115)⟩,Z2180,Z3737⟩,⟨⟨(R u7 Z340 7),(R (R Z5504 u117 117) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1421 90),(R Z7279 u108 108),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u126 Z2391 126),(R Z4610 u120 120)⟩,⟨⟨Z543,(R (R Z5705 u120 120) u124 124),Z543,Z543⟩,⟨Z1752,(R Z7819 u108 108),Z1752,Z1752⟩,(R u126 Z2816 126),(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R Z704 u94 94),Z6713,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1937,Z3437,(R (R Z5089 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5245 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1098,(R Z7073 u95 95),Z1098,Z1098⟩,Z2243,Z3827⟩,⟨⟨Z387,(R Z5556 u120 120),Z387,Z387⟩,⟨(R u62 Z1509 62),Z7429,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2480 u64 64),(R (R (R Z4764 u20 20) u84 84) u117 117)⟩,⟨⟨Z574,(R (R Z5748 u117 117) u124 124),Z574,Z574⟩,(R Z1789 u51 51),(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125),Z4969⟩,⟨⟨Z770,(R Z6814 u108 108),Z770,Z770⟩,Z1972,Z3506,(R (R (R Z5112 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5296 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z7163 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2259,Z3875⟩,⟨⟨Z462,Z5610,Z462,Z462⟩,⟨(R (R Z1632 u28 28) u64 64),Z7613,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2592,(R Z4835 u120 120)⟩,⟨⟨Z620,(R (R Z5784 u117 117) u124 124),Z620,Z620⟩,Z1829,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z5005⟩,⟨⟨Z804,Z6886,Z804,Z804⟩,Z2067,Z3595,(R (R Z5132 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5139 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z810,(R Z6891 u28 28),Z810,Z810⟩,(R Z2078 u103 103),Z3615⟩,⟨⟨Z268,(R (R Z5308 u117 117) u124 124),Z268,Z268⟩,⟨(R u7 Z1146 7),Z7182,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2316 u47 47),Z3881⟩,⟨⟨(R u90 Z476 90),(R Z5629 u120 120),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z7643 u28 28) u95 95),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,(R (R Z2610 u116 116) u122 122),Z4842⟩,⟨⟨Z635,(R Z5800 u124 124),Z635,Z635⟩,(R u52 Z1834 52),Z3341,Z5014⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z899 90),(R Z6923 u95 95),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u121 Z2128 121),Z3696⟩,⟨⟨(R u7 Z315 7),Z5464,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z7244 u108 108),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R u62 Z2364 62),(R (R Z4154 u20 20) u84 84)⟩,⟨⟨Z518,(R Z5670 u124 124),Z518,Z518⟩,⟨Z1723,(R Z7714 u108 108),Z1723,Z1723⟩,(R u62 Z2774 62),(R Z4887 u124 124)⟩,⟨⟨Z664,(R (R Z5847 u117 117) u120 120),Z664,Z664⟩,Z1879,Z3388,(R (R Z5058 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5210,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1054,(R Z7027 u108 108),Z1054,Z1054⟩,(R (R Z2188 u108 108) u122 122),Z3759⟩,⟨⟨(R u71 Z361 71),Z5515,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1447,Z7332,Z1447,Z1447⟩,(R u127 (R u111 Z2430 111) 127),(R Z4749 u124 124)⟩,⟨⟨Z548,(R Z5722 u120 120),Z548,Z548⟩,Z1758,(R u52 Z2897 52),(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨(R u7 Z716 7),(R Z6744 u108 108),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1954,Z3454,(R (R Z5095 u20 20) u84 84)⟩⟩,⟨⟨⟨Z163,(R Z5256 u124 124),Z163,Z163⟩,⟨Z1105,Z7107,Z1105,Z1105⟩,Z2248,Z3854⟩,⟨⟨(R u65 Z418 65),(R Z5570 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,(R Z7456 u95 95),Z1554,Z1554⟩,(R (R Z2506 u108 108) u128 128),Z4777⟩,⟨⟨Z583,(R Z5759 u124 124),Z583,Z583⟩,(R Z1813 u103 103),(R u57 Z3022 57),Z4981⟩,⟨⟨Z780,(R Z6843 u28 28),Z780,Z780⟩,(R u7 Z1981 7),Z3545,(R (R Z5118 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z6895,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2083,Z3620⟩,⟨⟨Z289,(R Z5428 u120 120),Z289,Z289⟩,⟨(R Z1205 u20 20),(R Z7192 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u111 Z2332 111),Z4010⟩,⟨⟨Z481,(R Z5640 u120 120),Z481,Z481⟩,⟨(R u1 Z1672 1),Z7667,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u119 (R u115 Z2652 115) 119),Z4859⟩,⟨⟨(R Z646 u69 69),(R (R Z5811 u117 117) u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u52 Z1838 52),Z3355,(R Z5026 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z913 u84 84),Z6941,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2151,Z3712⟩,⟨⟨(R u71 Z320 71),(R Z5478 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),(R Z7260 u95 95),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u126 Z2377 126),(R (R (R Z4178 u20 20) u84 84) u120 120)⟩,⟨⟨Z525,(R Z5684 u120 120),Z525,Z525⟩,⟨Z1740,(R (R Z7759 u28 28) u108 108),Z1740,Z1740⟩,(R u62 Z2783 62),(R (R Z4898 u117 117) u120 120)⟩,⟨⟨Z680,(R (R Z5860 u120 120) u124 124),Z680,Z680⟩,(R (R (R Z1921 u69 69) u103 103) u117 117),Z3415,(R (R Z5063 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5223,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z7044 u95 95),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2213,Z3776⟩,⟨⟨(R u71 Z365 71),Z5525,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1470,Z7377,Z1470,Z1470⟩,(R u127 (R u111 Z2443 111) 127),(R (R Z4755 u20 20) u84 84)⟩,⟨⟨Z555,Z5732,Z555,Z555⟩,Z1762,(R u57 Z2940 57),Z4924⟩,⟨⟨(R u71 Z736 71),Z6772,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1962,Z3470,(R (R (R Z5100 u20 20) u84 84) u124 124)⟩⟩,⟨⟨⟨Z182,Z5268,Z182,Z182⟩,⟨Z1114,(R (R Z7133 u28 28) u108 108),Z1114,Z1114⟩,Z2252,Z3861⟩,⟨⟨(R u65 Z431 65),(R (R Z5582 u117 117) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1578 u63 63),(R Z7470 u108 108),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u121 Z2541 121),Z4806⟩,⟨⟨(R Z594 u108 108),Z5768,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1822,(R u62 (R u57 Z3130 57) 62),Z4991⟩,⟨⟨Z796,(R Z6859 u108 108),Z796,Z796⟩,Z2041,Z3572,(R (R (R Z5124 u20 20) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5150 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z6906,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2112 121),Z3647⟩,⟨⟨(R Z294 u69 69),Z5444,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z7198 u108 108),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,(R Z2346 u125 125),(R (R Z4050 u20 20) u84 84)⟩,⟨⟨(R u90 Z485 90),Z5653,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1695 65),(R Z7678 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u52 Z2677 52),(R Z4866 u124 124)⟩,⟨⟨(R Z651 u69 69),(R Z5825 u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1857,Z3373,(R Z5034 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z940 u20 20) u51 51),(R Z6978 u108 108),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,Z2161,Z3719⟩,⟨⟨(R u7 Z336 7),(R Z5492 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1390 u89 89) u95 95) u123 123),Z7267,(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R (R Z1390 u89 89) u95 95) u123 123)⟩,(R u126 Z2386 126),Z4554⟩,⟨⟨Z538,(R Z5691 u124 124),Z538,Z538⟩,⟨Z1746,Z7798,Z1746,Z1746⟩,(R u62 Z2790 62),(R (R Z4907 u20 20) u84 84)⟩,⟨⟨(R Z701 u94 94),(R Z6219 u108 108),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1925,Z3427,(R (R (R Z5070 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5235,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z7059 u95 95),Z1079,Z1079⟩,Z2230,Z3801⟩,⟨⟨(R u71 Z369 71),Z5544,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z7419 u108 108),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,Z2472,(R (R Z4760 u20 20) u84 84)⟩,⟨⟨Z564,(R Z5740 u120 120),Z564,Z564⟩,Z1770,(R u57 Z2946 57),Z4954⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z6794,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,Z1968,Z3501,(R (R Z5106 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5283 u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1126 u94 94),(R Z7154 u108 108),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2256,Z3868⟩,⟨⟨Z453,(R Z5596 u124 124),Z453,Z453⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7508 u108 108),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u52 Z2572 52),(R Z4824 u124 124)⟩,⟨⟨(R Z598 u108 108),(R Z5776 u120 120),(R Z598 u108 108),(R Z598 u108 108)⟩,(R u52 Z1826 52),(R u62 Z3193 62),(R Z4999 u120 120)⟩,⟨⟨Z800,(R Z6874 u108 108),Z800,Z800⟩,Z2053,Z3591,(R (R Z5129 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5155 u20 20) u84 84) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z6912,Z864,Z864⟩,(R u121 Z2121 121),Z3677⟩,⟨⟨(R u7 Z304 7),(R Z5451 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u90 Z1328 90),Z7232,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u62 Z2356 62),(R (R Z4134 u20 20) u84 84)⟩,⟨⟨Z503,(R Z5661 u124 124),Z503,Z503⟩,⟨(R u65 Z1703 65),Z7705,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2741 u55 55),(R Z4873 u120 120)⟩,⟨⟨Z655,(R (R Z5835 u120 120) u124 124),Z655,Z655⟩,(R (R Z1868 u108 108) u116 116),Z3382,(R Z5044 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5181 u20 20) u84 84) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z7005 u95 95) u108 108),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,(R (R Z2183 u108 108) u122 122),Z3738⟩,⟨⟨(R u7 Z341 7),(R (R Z5506 u120 120) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1423 90),(R Z7283 u108 108),(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u126 Z2393 126),(R Z4614 u124 124)⟩,⟨⟨Z544,Z5709,Z544,Z544⟩,⟨Z1753,(R Z7823 u108 108),Z1753,Z1753⟩,(R u126 Z2818 126),(R (R Z4911 u20 20) u84 84)⟩,⟨⟨Z705,Z6724,Z705,Z705⟩,Z1945,Z3443,(R (R Z5090 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5248,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1100,Z7076,Z1100,Z1100⟩,Z2244,Z3830⟩,⟨⟨(R u1 Z389 1),(R Z5557 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1510 62),(R Z7430 u108 108),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u111 Z2482 111),(R (R (R Z4765 u20 20) u84 84) u120 120)⟩,⟨⟨Z575,(R (R Z5750 u120 120) u124 124),Z575,Z575⟩,(R Z1790 u51 51),(R u62 (R u57 Z2966 57) 62),Z4970⟩,⟨⟨Z771,(R Z6825 u108 108),Z771,Z771⟩,Z1973,Z3521,(R (R (R Z5113 u20 20) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5299 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z7173,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2260,Z3876⟩,⟨⟨Z467,(R Z5614 u120 120),Z467,Z467⟩,⟨Z1649,(R Z7614 u108 108),Z1649,Z1649⟩,Z2596,(R Z4836 u124 124)⟩,⟨⟨Z625,(R (R Z5786 u120 120) u124 124),Z625,Z625⟩,(R u52 Z1830 52),Z3321,Z5006⟩,⟨⟨Z806,Z6887,Z806,Z806⟩,Z2069,Z3596,(R (R (R Z5134 u20 20) u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5140 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R Z6892 u95 95),Z811,Z811⟩,(R (R Z2079 u103 103) u120 120),Z3616⟩,⟨⟨Z269,(R (R Z5310 u120 120) u124 124),Z269,Z269⟩,⟨Z1182,Z7183,Z1182,Z1182⟩,(R Z2318 u47 47),Z3974⟩,⟨⟨(R u90 Z478 90),(R Z5630 u124 124),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7653 u95 95),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R Z2611 u122 122),(R Z4846 u120 120)⟩,⟨⟨Z637,(R Z5803 u117 117),Z637,Z637⟩,(R u52 Z1835 52),Z3351,Z5015⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5163 u20 20) u84 84) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z907 90),Z6927,(R u90 Z907 90),(R u90 Z907 90)⟩,Z2131,Z3707⟩,⟨⟨(R u7 Z316 7),Z5466,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1341,(R (R Z7253 u28 28) u108 108),Z1341,Z1341⟩,(R u62 Z2365 62),(R (R Z4158 u20 20) u84 84)⟩,⟨⟨Z519,Z5672,Z519,Z519⟩,⟨Z1729,(R Z7723 u108 108),Z1729,Z1729⟩,(R u62 Z2777 62),(R Z4890 u117 117)⟩,⟨⟨Z675,(R (R Z5850 u120 120) u124 124),Z675,Z675⟩,Z1902,Z3390,(R (R Z5059 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5219 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z7038,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2189,Z3760⟩,⟨⟨(R u71 Z362 71),(R Z5518 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1455,(R Z7339 u108 108),Z1455,Z1455⟩,(R u127 (R u111 Z2433 111) 127),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨Z550,Z5725,Z550,Z550⟩,Z1759,(R (R Z2902 u55 55) u64 64),(R (R (R Z4918 u20 20) u84 84) u120 120)⟩,⟨⟨(R u7 Z719 7),(R Z6754 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1955,Z3456,(R (R Z5096 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5264 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1106,(R Z7114 u108 108),Z1106,Z1106⟩,Z2249,Z3858⟩,⟨⟨(R u65 Z422 65),(R Z5574 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1559,(R (R Z7457 u95 95) u108 108),Z1559,Z1559⟩,Z2507,(R Z4782 u124 124)⟩,⟨⟨Z584,Z5761,Z584,Z584⟩,Z1818,(R u57 Z3034 57),Z4982⟩,⟨⟨Z783,(R (R Z6844 u28 28) u108 108),Z783,Z783⟩,(R u7 Z1984 7),Z3547,(R (R Z5120 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z6896,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2086 57),Z3635⟩,⟨⟨Z291,(R Z5429 u124 124),Z291,Z291⟩,⟨(R Z1207 u20 20),(R Z7193 u95 95),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u111 Z2334 111),Z4014⟩,⟨⟨(R u90 Z482 90),(R Z5641 u124 124),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u65 Z1689 65),Z7668,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u115 Z2655 115),Z4861⟩,⟨⟨(R Z647 u69 69),(R (R Z5814 u120 120) u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1845,Z3357,(R Z5027 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5170 u20 20) u84 84) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z6942 u108 108),Z917,Z917⟩,Z2157,Z3713⟩,⟨⟨(R u71 Z327 71),(R Z5479 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1365 u28 28),(R (R Z7261 u95 95) u108 108),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u126 Z2380 126),(R (R (R Z4182 u20 20) u84 84) u124 124)⟩,⟨⟨Z529,(R Z5685 u124 124),Z529,Z529⟩,⟨Z1741,(R Z7777 u95 95),Z1741,Z1741⟩,(R u62 Z2786 62),(R (R Z4899 u117 117) u124 124)⟩,⟨⟨Z687,(R (R (R Z5869 u117 117) u120 120) u124 124),Z687,Z687⟩,(R (R Z1922 u69 69) u117 117),Z3422,(R (R Z5064 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,Z5229,Z88,Z88⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z7047,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,(R Z2214 u47 47),Z3778⟩,⟨⟨(R u71 Z366 71),(R Z5529 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1472,Z7378,Z1472,Z1472⟩,(R u127 (R u111 Z2446 111) 127),(R (R Z4756 u20 20) u84 84)⟩,⟨⟨Z557,(R Z5735 u120 120),Z557,Z557⟩,Z1763,(R u57 Z2941 57),Z4925⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z6783 u28 28),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,Z1963,Z3471,(R (R Z5102 u20 20) u84 84)⟩⟩,⟨⟨⟨Z185,Z5270,Z185,Z185⟩,⟨Z1121,(R (R Z7141 u95 95) u108 108),Z1121,Z1121⟩,Z2253,Z3863⟩,⟨⟨(R Z436 u89 89),(R (R Z5584 u120 120) u124 124),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1579 u63 63),Z7474,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u121 Z2542 121),(R Z4810 u120 120)⟩,⟨⟨(R Z595 u108 108),(R Z5770 u117 117),(R Z595 u108 108),(R Z595 u108 108)⟩,Z1823,(R u62 (R u57 Z3131 57) 62),Z4992⟩,⟨⟨Z797,Z6864,Z797,Z797⟩,Z2042,Z3575,(R (R (R Z5125 u20 20) u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5151 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z6909,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2115 121),Z3649⟩,⟨⟨(R Z295 u69 69),Z5446,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z7220,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,Z2348,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u90 Z486 90),Z5655,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1698 65),(R (R Z7693 u28 28) u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u52 Z2678 52),Z4868⟩,⟨⟨Z652,(R Z5826 u124 124),Z652,Z652⟩,(R (R Z1865 u108 108) u116 116),Z3375,Z5036⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5176 u20 20) u84 84) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z942 u20 20) u51 51),(R Z6983 u95 95),(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,Z2162,Z3733⟩,⟨⟨(R u7 Z337 7),(R Z5497 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1391 u89 89) u123 123),Z7273,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,(R u126 Z2388 126),Z4562⟩,⟨⟨Z540,(R (R Z5702 u117 117) u120 120),Z540,Z540⟩,⟨Z1749,(R Z7799 u108 108),Z1749,Z1749⟩,(R u62 Z2792 62),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R Z702 u94 94),(R Z6335 u108 108),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1928,Z3428,(R (R (R Z5071 u20 20) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5241,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,Z7063,Z1082,Z1082⟩,(R u111 Z2233 111),Z3806⟩,⟨⟨(R u71 Z370 71),(R Z5548 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1499 u89 89) u95 95) u125 125),Z7423,(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R (R Z1499 u89 89) u95 95) u125 125)⟩,(R (R Z2475 u47 47) u64 64),(R (R Z4761 u20 20) u84 84)⟩,⟨⟨(R Z569 u28 28),(R Z5741 u124 124),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1787,(R u57 Z2948 57),(R Z4963 u120 120)⟩,⟨⟨Z758,Z6799,Z758,Z758⟩,Z1969,Z3503,(R (R Z5109 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5290 u124 124),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1127 u94 94),Z7158,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2257,Z3873⟩,⟨⟨Z458,(R Z5605 u120 120),Z458,Z458⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z7518 u108 108),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u52 Z2576 52),Z4828⟩,⟨⟨Z599,(R Z5777 u124 124),Z599,Z599⟩,Z1827,(R (R u62 Z3194 62) u64 64),(R Z5000 u124 124)⟩,⟨⟨Z802,Z6884,Z802,Z802⟩,Z2055,Z3593,(R (R Z5130 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5157 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),(R Z6913 u108 108),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u121 Z2123 121),Z3689⟩,⟨⟨(R u7 Z305 7),(R Z5452 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z7234 u108 108),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,(R u62 Z2358 62),(R (R Z4138 u20 20) u84 84)⟩,⟨⟨Z514,Z5663,Z514,Z514⟩,⟨(R u65 Z1704 65),(R Z7708 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2743 u55 55),(R Z4874 u124 124)⟩,⟨⟨Z657,(R Z5839 u117 117),Z657,Z657⟩,(R (R Z1869 u108 108) u116 116),Z3384,(R Z5045 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z7009,Z1023,Z1023⟩,(R (R Z2185 u108 108) u122 122),Z3739⟩,⟨⟨(R u7 Z342 7),Z5509,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1426,(R Z7298 u95 95),Z1426,Z1426⟩,(R u126 Z2394 126),(R Z4666 u124 124)⟩,⟨⟨Z545,Z5710,Z545,Z545⟩,Z1754,(R (R Z2821 u117 117) u120 120),(R (R Z4912 u20 20) u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z6727 u108 108),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1948,Z3445,(R (R Z5091 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5251,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1101,Z7077,Z1101,Z1101⟩,Z2245,Z3833⟩,⟨⟨(R u1 Z392 1),(R Z5562 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1515 62),Z7439,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u111 Z2484 111),(R (R (R Z4766 u20 20) u84 84) u124 124)⟩,⟨⟨Z577,Z5754,Z577,Z577⟩,(R u115 Z1794 115),(R u62 (R u57 Z2970 57) 62),(R Z4976 u120 120)⟩,⟨⟨Z774,Z6832,Z774,Z774⟩,Z1974,Z3524,(R (R Z5115 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5300 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z7176,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2261,Z3877⟩,⟨⟨(R u90 Z469 90),(R Z5615 u124 124),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z7633 u28 28),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,Z2605,Z4839⟩,⟨⟨Z628,(R Z5793 u120 120),Z628,Z628⟩,Z1831,Z3326,(R Z5009 u120 120)⟩,⟨⟨Z807,Z6888,Z807,Z807⟩,Z2071,Z3611,(R (R (R Z5135 u20 20) u84 84) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19739 ok19739)
